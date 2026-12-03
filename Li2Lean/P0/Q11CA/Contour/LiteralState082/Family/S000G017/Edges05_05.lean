/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G017.Coordinates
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
def q11EdgeS000G017082P05U : Rat := ((957009549258913766557 : Rat) / 625112612896104402500)
def q11EdgeS000G017082P05LogArgument : Rat := ((916236373178037480711154294098732691634249 : Rat) / 390765778801794872145951760179882006250000)
def q11EdgeS000G017082P05AtanArgument : Rat := ((957009549258913766557 : Rat) / 19211866262500000000)
theorem q11EdgeS000G017082P05U_exact : q11EdgeS000G017082X - pinnedEdge 5 = q11EdgeS000G017082P05U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 32 - (28 : Int) * 1250225225792208805000) * (625112612896104402500 : Int) = (957009549258913766557 : Int) * 1250225225792208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G017082X - pinnedEdge 5) = N3.frac (957009549258913766557) (625112612896104402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082P05U = N3.frac (957009549258913766557) (625112612896104402500) := rfl
  have hInt9 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (957009549258913766557 : Int) * 625112612896104402500 = (957009549258913766557 : Int) * 625112612896104402500 := rfl
  have hBridge12 : (q11EdgeS000G017082X - pinnedEdge 5) = q11EdgeS000G017082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082P05LogArgument_exact : q11EdgeS000G017082P05U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082P05LogArgument := by
  have hBridge1 : q11EdgeS000G017082P05U = N3.frac (957009549258913766557) (625112612896104402500) := rfl
  have hInt2 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957009549258913766557 : Int) * (957009549258913766557 : Int) * (390765778801794872145951760179882006250000 : Int) = (915867277372749294992248044098732691634249 : Int) * 625112612896104402500 * 625112612896104402500 := rfl
  have hBridge6 : (q11EdgeS000G017082P05U * q11EdgeS000G017082P05U) = N3.frac (915867277372749294992248044098732691634249) (390765778801794872145951760179882006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05U ^ 2) = (q11EdgeS000G017082P05U * q11EdgeS000G017082P05U) := pow_two q11EdgeS000G017082P05U
  have hBridge8 : (q11EdgeS000G017082P05U ^ 2) = N3.frac (915867277372749294992248044098732691634249) (390765778801794872145951760179882006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt10 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7684746505000000 : Int) * (7684746505000000 : Int) * (62522524608287179543352281628781121 : Int) = (59055328846109715025000000000000 : Int) * 250045045158441761 * 250045045158441761 := rfl
  have hBridge14 : (q11EdgeS000G017082Y * q11EdgeS000G017082Y) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G017082Y ^ 2) = (q11EdgeS000G017082Y * q11EdgeS000G017082Y) := pow_two q11EdgeS000G017082Y
  have hBridge16 : (q11EdgeS000G017082Y ^ 2) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := hBridge15.trans hBridge14
  have hInt17 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((915867277372749294992248044098732691634249 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 390765778801794872145951760179882006250000) * (390765778801794872145951760179882006250000 : Int) = (916236373178037480711154294098732691634249 : Int) * 390765778801794872145951760179882006250000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082P05U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (916236373178037480711154294098732691634249) (390765778801794872145951760179882006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082P05LogArgument = N3.frac (916236373178037480711154294098732691634249) (390765778801794872145951760179882006250000) := rfl
  have hInt23 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916236373178037480711154294098732691634249 : Int) * 390765778801794872145951760179882006250000 = (916236373178037480711154294098732691634249 : Int) * 390765778801794872145951760179882006250000 := rfl
  have hBridge26 : ((q11EdgeS000G017082P05U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082P05AtanArgument_exact : q11EdgeS000G017082P05U / q11EdgeS000G017082Y = q11EdgeS000G017082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G017082P05U = N3.frac (957009549258913766557) (625112612896104402500) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19211866262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (957009549258913766557 : Int) * 250045045158441761 * (19211866262500000000 : Int) = (957009549258913766557 : Int) * 625112612896104402500 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082P05U / q11EdgeS000G017082Y) = N3.frac (957009549258913766557) (19211866262500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082P05AtanArgument = N3.frac (957009549258913766557) (19211866262500000000) := rfl
  have hInt10 : (19211866262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19211866262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (957009549258913766557 : Int) * 19211866262500000000 = (957009549258913766557 : Int) * 19211866262500000000 := rfl
  have hBridge13 : (q11EdgeS000G017082P05U / q11EdgeS000G017082Y) = q11EdgeS000G017082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082P05LogK : Int := 1
def q11EdgeS000G017082P05LogDown : Rat := ((1289023503017 : Rat) / 1099511627776)
def q11EdgeS000G017082P05LogUp : Rat := ((644511751509 : Rat) / 549755813888)
def q11EdgeS000G017082P05LogY : Rat := ((189511875241 : Rat) / 2388535130793)
theorem q11EdgeS000G017082P05LogK_exact : logRed q11EdgeS000G017082P05LogArgument = q11EdgeS000G017082P05LogK := by
  have hBridge1 : q11EdgeS000G017082P05LogArgument = N3.frac (916236373178037480711154294098732691634249) (390765778801794872145951760179882006250000) := rfl
  have hInt2 : (390765778801794872145951760179882006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-119229985004006559210218442572940636571751 : Int) * 916236373178037480711154294098732691634249 + (279560941516204720143981141770942019647510 : Int) * 390765778801794872145951760179882006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082P05LogArgument.num = (916236373178037480711154294098732691634249 : Int) ∧ q11EdgeS000G017082P05LogArgument.den = (390765778801794872145951760179882006250000 : Nat) := N3.canonical hInt2 (-119229985004006559210218442572940636571751) (279560941516204720143981141770942019647510) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 916236373178037480711154294098732691634249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (916236373178037480711154294098732691634249 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 916236373178037480711154294098732691634249 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390765778801794872145951760179882006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390765778801794872145951760179882006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390765778801794872145951760179882006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (781531557603589744291903520359764012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916236373178037480711154294098732691634249 : Int) * 1 * (781531557603589744291903520359764012500000 : Int) = (916236373178037480711154294098732691634249 : Int) * 390765778801794872145951760179882006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082P05LogArgument / pow2z (1 : Int)) = N3.frac (916236373178037480711154294098732691634249) (781531557603589744291903520359764012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (781531557603589744291903520359764012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781531557603589744291903520359764012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (916236373178037480711154294098732691634249 : Int) * 3 ≤ (4 : Int) * 781531557603589744291903520359764012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377417110880246535034151199142857975097253 rfl
  have hBridge42 : (q11EdgeS000G017082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (781531557603589744291903520359764012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781531557603589744291903520359764012499999 rfl
  have hInt45 : (2 : Int) * 781531557603589744291903520359764012500000 ≤ (916236373178037480711154294098732691634249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185646004326932953549655841576670049902747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G017082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G017082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 916236373178037480711154294098732691634249 : Int) - (Nat.log2 390765778801794872145951760179882006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G017082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G017082P05LogDown_exact : rdn (q11EdgeS000G017082P05LogArgument / pow2z q11EdgeS000G017082P05LogK) = q11EdgeS000G017082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G017082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P05LogArgument = N3.frac (916236373178037480711154294098732691634249) (390765778801794872145951760179882006250000) := rfl
  have hInt10 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781531557603589744291903520359764012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916236373178037480711154294098732691634249 : Int) * 1 * (781531557603589744291903520359764012500000 : Int) = (916236373178037480711154294098732691634249 : Int) * 390765778801794872145951760179882006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P05LogArgument / pow2z q11EdgeS000G017082P05LogK) = N3.frac (916236373178037480711154294098732691634249) (781531557603589744291903520359764012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781531557603589744291903520359764012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289023503017 : Int) * 781531557603589744291903520359764012500000 ≤ (916236373178037480711154294098732691634249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51002628574703979252625145277199908800224 rfl
  have hInt18 : (916236373178037480711154294098732691634249 : Int) * 1099511627776 < ((1289023503017 : Int)+1) * 781531557603589744291903520359764012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730528929028885765039278375082564103699775 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082P05LogArgument / pow2z q11EdgeS000G017082P05LogK)) = N3.frac (1289023503017) 1099511627776 := root129_rdn_cert (1289023503017 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P05LogDown = N3.frac (1289023503017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289023503017 : Int) * 1099511627776 = (1289023503017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082P05LogArgument / pow2z q11EdgeS000G017082P05LogK)) = q11EdgeS000G017082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P05LogUp_exact : rup (q11EdgeS000G017082P05LogArgument / pow2z q11EdgeS000G017082P05LogK) = q11EdgeS000G017082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G017082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P05LogArgument = N3.frac (916236373178037480711154294098732691634249) (390765778801794872145951760179882006250000) := rfl
  have hInt10 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781531557603589744291903520359764012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916236373178037480711154294098732691634249 : Int) * 1 * (781531557603589744291903520359764012500000 : Int) = (916236373178037480711154294098732691634249 : Int) * 390765778801794872145951760179882006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P05LogArgument / pow2z q11EdgeS000G017082P05LogK) = N3.frac (916236373178037480711154294098732691634249) (781531557603589744291903520359764012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781531557603589744291903520359764012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289023503018 : Int)-1) * 781531557603589744291903520359764012500000 < (916236373178037480711154294098732691634249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51002628574703979252625145277199908800223 rfl
  have hInt18 : (916236373178037480711154294098732691634249 : Int) * 1099511627776 ≤ (1289023503018 : Int) * 781531557603589744291903520359764012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730528929028885765039278375082564103699776 rfl
  have hBridge19 : (rup (q11EdgeS000G017082P05LogArgument / pow2z q11EdgeS000G017082P05LogK)) = N3.frac (1289023503018) 1099511627776 := root129_rup_cert (1289023503018 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P05LogUp = N3.frac (644511751509) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289023503018 : Int) * 549755813888 = (644511751509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082P05LogArgument / pow2z q11EdgeS000G017082P05LogK)) = q11EdgeS000G017082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P05LogY_exact : logCoordinate q11EdgeS000G017082P05LogDown = q11EdgeS000G017082P05LogY := by
  have hBridge1 : q11EdgeS000G017082P05LogDown = N3.frac (1289023503017) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289023503017 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189511875241 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082P05LogDown - (1 : Rat)) = N3.frac (189511875241) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289023503017 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388535130793 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082P05LogDown + (1 : Rat)) = N3.frac (2388535130793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189511875241 : Int) * 1099511627776 * (2388535130793 : Int) = (189511875241 : Int) * 1099511627776 * (2388535130793 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082P05LogDown - (1 : Rat)) / (q11EdgeS000G017082P05LogDown + (1 : Rat))) = N3.frac (189511875241) (2388535130793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082P05LogDown = ((q11EdgeS000G017082P05LogDown - (1 : Rat)) / (q11EdgeS000G017082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082P05LogDown = N3.frac (189511875241) (2388535130793) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt23 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189511875241 : Int) * 2388535130793 = (189511875241 : Int) * 2388535130793 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082P05LogDown = q11EdgeS000G017082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082P05LogH0 : Rat := ((37012662955361537428588625695157902652295408247492926957812816260331423839586171899839953219480176138830371684545353695092276 : Rat) / 36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855)
def q11EdgeS000G017082P05LogH1 : Rat := ((2166190608730983425867857212406191272467363408836980944560407747782697131342525504673183458115473141 : Rat) / 6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895)
def q11EdgeS000G017082P05LogH2 : Rat := ((227980657749272315449497096746322610612324942559870172908360619758586798496 : Rat) / 1134775576241802282758805506389951400257859258008759516705922981740325235855)
def q11EdgeS000G017082P05LogH3 : Rat := ((5710982125338535073479194437729613530567565825065 : Rat) / 39781092780602724320128025222639721589832472416979)
def q11EdgeS000G017082P05LogH4 : Rat := ((778757204186072999063828 : Rat) / 6972900086817296642766371)
def q11EdgeS000G017082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P05LogP1 : Rat := ((35914750857360348808081 : Rat) / 5705100071032333616808849)
def q11EdgeS000G017082P05LogP2 : Rat := ((1289869329146265909776821897814319397370902561 : Rat) / 32548166820493138080104747909432499482590204704801)
def q11EdgeS000G017082P05LogP3 : Rat := ((46325335594838671536845094927163154859195956673435087719927540395441 : Rat) / 185690548839567646269622719227446592769467878583251557279151033375689584049)
def q11EdgeS000G017082P05LogP4 : Rat := ((1663762886272238062820201318535366858990266241632318572192424659010866342776120143756358721 : Rat) / 1059383163374650393393330901226559886143713422353045138869581931340020528804767132419733235552449601)
def q11EdgeS000G017082P05LogP5 : Rat := ((59753629546190190474977450484998136830272746716603693758897957428456464733383075235155222052666432136177019624401 : Rat) / 6043886960619176248206772277780792287891247184555787096790922372135982187803543577099221028083627838440380932101450523319249)
def q11EdgeS000G017082P05LogP6 : Rat := ((2146036717974426813631672886933954383906062667662180978234212115267667150517909844709360090355793575753597191287311896563332846653584481 : Rat) / 34480979928339857342626629635903728356699615773010924166857830441974636755011426513383456579448499200438102852758487169238588676380008796910635234401)
theorem q11EdgeS000G017082P05LogH6_exact : hsum (q11EdgeS000G017082P05LogY ^ 2) 6 0 = q11EdgeS000G017082P05LogH6 := by
  have hBridge1 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt2 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge6 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge8 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082P05LogH5_exact : hsum (q11EdgeS000G017082P05LogY ^ 2) 5 1 = q11EdgeS000G017082P05LogH5 := by
  have hBridge1 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt2 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge6 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge8 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35914750857360348808081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5705100071032333616808849 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH6)) = q11EdgeS000G017082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P05LogY ^ 2) 5 0 q11EdgeS000G017082P05LogH6 q11EdgeS000G017082P05LogH5 q11EdgeS000G017082P05LogH6_exact hBridge32
theorem q11EdgeS000G017082P05LogH4_exact : hsum (q11EdgeS000G017082P05LogY ^ 2) 4 2 = q11EdgeS000G017082P05LogH4 := by
  have hBridge1 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt2 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge6 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge8 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P05LogH4 = N3.frac (778757204186072999063828) (6972900086817296642766371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62756100781355669784897339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35914750857360348808081 : Int) * (1 : Int) * (62756100781355669784897339 : Int) = (35914750857360348808081 : Int) * 5705100071032333616808849 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH5) = N3.frac (35914750857360348808081) (62756100781355669784897339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62756100781355669784897339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6972900086817296642766371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62756100781355669784897339 + (35914750857360348808081 : Int) * 9) * (6972900086817296642766371 : Int) = (778757204186072999063828 : Int) * 9 * 62756100781355669784897339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH5)) = N3.frac (778757204186072999063828) (6972900086817296642766371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6972900086817296642766371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6972900086817296642766371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (778757204186072999063828 : Int) * 6972900086817296642766371 = (778757204186072999063828 : Int) * 6972900086817296642766371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH5)) = q11EdgeS000G017082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P05LogY ^ 2) 4 1 q11EdgeS000G017082P05LogH5 q11EdgeS000G017082P05LogH4 q11EdgeS000G017082P05LogH5_exact hBridge32
theorem q11EdgeS000G017082P05LogH3_exact : hsum (q11EdgeS000G017082P05LogY ^ 2) 3 3 = q11EdgeS000G017082P05LogH3 := by
  have hBridge1 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt2 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge6 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge8 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P05LogH3 = N3.frac (5710982125338535073479194437729613530567565825065) (39781092780602724320128025222639721589832472416979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P05LogH4 = N3.frac (778757204186072999063828) (6972900086817296642766371) := rfl
  have hInt19 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6972900086817296642766371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39781092780602724320128025222639721589832472416979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35914750857360348808081 : Int) * (778757204186072999063828 : Int) * (39781092780602724320128025222639721589832472416979 : Int) = (27968870966717313460905120209653303448641194068 : Int) * 5705100071032333616808849 * 6972900086817296642766371 := rfl
  have hBridge23 : ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH4) = N3.frac (27968870966717313460905120209653303448641194068) (39781092780602724320128025222639721589832472416979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39781092780602724320128025222639721589832472416979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39781092780602724320128025222639721589832472416979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39781092780602724320128025222639721589832472416979 + (27968870966717313460905120209653303448641194068 : Int) * 7) * (39781092780602724320128025222639721589832472416979 : Int) = (5710982125338535073479194437729613530567565825065 : Int) * 7 * 39781092780602724320128025222639721589832472416979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH4)) = N3.frac (5710982125338535073479194437729613530567565825065) (39781092780602724320128025222639721589832472416979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39781092780602724320128025222639721589832472416979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39781092780602724320128025222639721589832472416979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5710982125338535073479194437729613530567565825065 : Int) * 39781092780602724320128025222639721589832472416979 = (5710982125338535073479194437729613530567565825065 : Int) * 39781092780602724320128025222639721589832472416979 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH4)) = q11EdgeS000G017082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P05LogY ^ 2) 3 2 q11EdgeS000G017082P05LogH4 q11EdgeS000G017082P05LogH3 q11EdgeS000G017082P05LogH4_exact hBridge32
theorem q11EdgeS000G017082P05LogH2_exact : hsum (q11EdgeS000G017082P05LogY ^ 2) 2 4 = q11EdgeS000G017082P05LogH2 := by
  have hBridge1 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt2 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge6 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge8 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P05LogH2 = N3.frac (227980657749272315449497096746322610612324942559870172908360619758586798496) (1134775576241802282758805506389951400257859258008759516705922981740325235855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P05LogH3 = N3.frac (5710982125338535073479194437729613530567565825065) (39781092780602724320128025222639721589832472416979) := rfl
  have hInt19 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39781092780602724320128025222639721589832472416979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226955115248360456551761101277990280051571851601751903341184596348065047171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35914750857360348808081 : Int) * (5710982125338535073479194437729613530567565825065 : Int) * (226955115248360456551761101277990280051571851601751903341184596348065047171 : Int) = (205108500182371779547199093666466112150618191623653913435204682104350265 : Int) * 5705100071032333616808849 * 39781092780602724320128025222639721589832472416979 := rfl
  have hBridge23 : ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH3) = N3.frac (205108500182371779547199093666466112150618191623653913435204682104350265) (226955115248360456551761101277990280051571851601751903341184596348065047171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226955115248360456551761101277990280051571851601751903341184596348065047171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1134775576241802282758805506389951400257859258008759516705922981740325235855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226955115248360456551761101277990280051571851601751903341184596348065047171 + (205108500182371779547199093666466112150618191623653913435204682104350265 : Int) * 5) * (1134775576241802282758805506389951400257859258008759516705922981740325235855 : Int) = (227980657749272315449497096746322610612324942559870172908360619758586798496 : Int) * 5 * 226955115248360456551761101277990280051571851601751903341184596348065047171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH3)) = N3.frac (227980657749272315449497096746322610612324942559870172908360619758586798496) (1134775576241802282758805506389951400257859258008759516705922981740325235855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1134775576241802282758805506389951400257859258008759516705922981740325235855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1134775576241802282758805506389951400257859258008759516705922981740325235855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227980657749272315449497096746322610612324942559870172908360619758586798496 : Int) * 1134775576241802282758805506389951400257859258008759516705922981740325235855 = (227980657749272315449497096746322610612324942559870172908360619758586798496 : Int) * 1134775576241802282758805506389951400257859258008759516705922981740325235855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH3)) = q11EdgeS000G017082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P05LogY ^ 2) 2 3 q11EdgeS000G017082P05LogH3 q11EdgeS000G017082P05LogH2 q11EdgeS000G017082P05LogH3_exact hBridge32
theorem q11EdgeS000G017082P05LogH1_exact : hsum (q11EdgeS000G017082P05LogY ^ 2) 1 5 = q11EdgeS000G017082P05LogH1 := by
  have hBridge1 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt2 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge6 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge8 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P05LogH1 = N3.frac (2166190608730983425867857212406191272467363408836980944560407747782697131342525504673183458115473141) (6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P05LogH2 = N3.frac (227980657749272315449497096746322610612324942559870172908360619758586798496) (1134775576241802282758805506389951400257859258008759516705922981740325235855) := rfl
  have hInt19 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1134775576241802282758805506389951400257859258008759516705922981740325235855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35914750857360348808081 : Int) * (227980657749272315449497096746322610612324942559870172908360619758586798496 : Int) * (6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895 : Int) = (8187868523362254140701672870606319211650881821518624640888998756729387480962827521875015323446176 : Int) * 5705100071032333616808849 * 1134775576241802282758805506389951400257859258008759516705922981740325235855 := rfl
  have hBridge23 : ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH2) = N3.frac (8187868523362254140701672870606319211650881821518624640888998756729387480962827521875015323446176) (6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895 + (8187868523362254140701672870606319211650881821518624640888998756729387480962827521875015323446176 : Int) * 3) * (6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895 : Int) = (2166190608730983425867857212406191272467363408836980944560407747782697131342525504673183458115473141 : Int) * 3 * 6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH2)) = N3.frac (2166190608730983425867857212406191272467363408836980944560407747782697131342525504673183458115473141) (6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2166190608730983425867857212406191272467363408836980944560407747782697131342525504673183458115473141 : Int) * 6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895 = (2166190608730983425867857212406191272467363408836980944560407747782697131342525504673183458115473141 : Int) * 6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH2)) = q11EdgeS000G017082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P05LogY ^ 2) 1 4 q11EdgeS000G017082P05LogH2 q11EdgeS000G017082P05LogH1 q11EdgeS000G017082P05LogH2_exact hBridge32
theorem q11EdgeS000G017082P05LogH0_exact : hsum (q11EdgeS000G017082P05LogY ^ 2) 0 6 = q11EdgeS000G017082P05LogH0 := by
  have hBridge1 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt2 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge6 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge8 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P05LogH0 = N3.frac (37012662955361537428588625695157902652295408247492926957812816260331423839586171899839953219480176138830371684545353695092276) (36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P05LogH1 = N3.frac (2166190608730983425867857212406191272467363408836980944560407747782697131342525504673183458115473141) (6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895) := rfl
  have hInt19 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35914750857360348808081 : Int) * (2166190608730983425867857212406191272467363408836980944560407747782697131342525504673183458115473141 : Int) * (36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855 : Int) = (77798196022127022880572886497505337404453230763116921868290652833754914120072262011380270080228237250265988369822719252421 : Int) * 5705100071032333616808849 * 6474008220622863515181466618606754859767137581046386959758556247077903231584688031453925328376080895 := rfl
  have hBridge23 : ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH1) = N3.frac (77798196022127022880572886497505337404453230763116921868290652833754914120072262011380270080228237250265988369822719252421) (36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855 + (77798196022127022880572886497505337404453230763116921868290652833754914120072262011380270080228237250265988369822719252421 : Int) * 1) * (36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855 : Int) = (37012662955361537428588625695157902652295408247492926957812816260331423839586171899839953219480176138830371684545353695092276 : Int) * 1 * 36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH1)) = N3.frac (37012662955361537428588625695157902652295408247492926957812816260331423839586171899839953219480176138830371684545353695092276) (36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37012662955361537428588625695157902652295408247492926957812816260331423839586171899839953219480176138830371684545353695092276 : Int) * 36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855 = (37012662955361537428588625695157902652295408247492926957812816260331423839586171899839953219480176138830371684545353695092276 : Int) * 36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P05LogY ^ 2) * q11EdgeS000G017082P05LogH1)) = q11EdgeS000G017082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P05LogY ^ 2) 0 5 q11EdgeS000G017082P05LogH1 q11EdgeS000G017082P05LogH0 q11EdgeS000G017082P05LogH1_exact hBridge32
theorem q11EdgeS000G017082P05LogP0_exact : (q11EdgeS000G017082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P05LogP0 := by
  have hBridge1 : q11EdgeS000G017082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082P05LogP1_exact : (q11EdgeS000G017082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P05LogP1 := by
  have hBridge1 : q11EdgeS000G017082P05LogP1 = N3.frac (35914750857360348808081) (5705100071032333616808849) := rfl
  have hBridge2 : q11EdgeS000G017082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt4 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge8 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge10 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35914750857360348808081 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 1 * 5705100071032333616808849 := rfl
  have hBridge15 : (q11EdgeS000G017082P05LogP0 * (q11EdgeS000G017082P05LogY ^ 2)) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35914750857360348808081 : Int) * 5705100071032333616808849 = (35914750857360348808081 : Int) * 5705100071032333616808849 := rfl
  have hBridge19 : (q11EdgeS000G017082P05LogP0 * (q11EdgeS000G017082P05LogY ^ 2)) = q11EdgeS000G017082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P05LogY ^ 2) 0 q11EdgeS000G017082P05LogP0 q11EdgeS000G017082P05LogP1 q11EdgeS000G017082P05LogP0_exact hBridge19
theorem q11EdgeS000G017082P05LogP2_exact : (q11EdgeS000G017082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P05LogP2 := by
  have hBridge1 : q11EdgeS000G017082P05LogP2 = N3.frac (1289869329146265909776821897814319397370902561) (32548166820493138080104747909432499482590204704801) := rfl
  have hBridge2 : q11EdgeS000G017082P05LogP1 = N3.frac (35914750857360348808081) (5705100071032333616808849) := rfl
  have hBridge3 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt4 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge8 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge10 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge9.trans hBridge8
  have hInt11 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32548166820493138080104747909432499482590204704801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35914750857360348808081 : Int) * (35914750857360348808081 : Int) * (32548166820493138080104747909432499482590204704801 : Int) = (1289869329146265909776821897814319397370902561 : Int) * 5705100071032333616808849 * 5705100071032333616808849 := rfl
  have hBridge15 : (q11EdgeS000G017082P05LogP1 * (q11EdgeS000G017082P05LogY ^ 2)) = N3.frac (1289869329146265909776821897814319397370902561) (32548166820493138080104747909432499482590204704801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32548166820493138080104747909432499482590204704801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32548166820493138080104747909432499482590204704801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1289869329146265909776821897814319397370902561 : Int) * 32548166820493138080104747909432499482590204704801 = (1289869329146265909776821897814319397370902561 : Int) * 32548166820493138080104747909432499482590204704801 := rfl
  have hBridge19 : (q11EdgeS000G017082P05LogP1 * (q11EdgeS000G017082P05LogY ^ 2)) = q11EdgeS000G017082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P05LogY ^ 2) 1 q11EdgeS000G017082P05LogP1 q11EdgeS000G017082P05LogP2 q11EdgeS000G017082P05LogP1_exact hBridge19
theorem q11EdgeS000G017082P05LogP3_exact : (q11EdgeS000G017082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P05LogP3 := by
  have hBridge1 : q11EdgeS000G017082P05LogP3 = N3.frac (46325335594838671536845094927163154859195956673435087719927540395441) (185690548839567646269622719227446592769467878583251557279151033375689584049) := rfl
  have hBridge2 : q11EdgeS000G017082P05LogP2 = N3.frac (1289869329146265909776821897814319397370902561) (32548166820493138080104747909432499482590204704801) := rfl
  have hBridge3 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt4 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge8 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge10 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge9.trans hBridge8
  have hInt11 : (32548166820493138080104747909432499482590204704801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185690548839567646269622719227446592769467878583251557279151033375689584049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1289869329146265909776821897814319397370902561 : Int) * (35914750857360348808081 : Int) * (185690548839567646269622719227446592769467878583251557279151033375689584049 : Int) = (46325335594838671536845094927163154859195956673435087719927540395441 : Int) * 32548166820493138080104747909432499482590204704801 * 5705100071032333616808849 := rfl
  have hBridge15 : (q11EdgeS000G017082P05LogP2 * (q11EdgeS000G017082P05LogY ^ 2)) = N3.frac (46325335594838671536845094927163154859195956673435087719927540395441) (185690548839567646269622719227446592769467878583251557279151033375689584049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185690548839567646269622719227446592769467878583251557279151033375689584049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185690548839567646269622719227446592769467878583251557279151033375689584049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46325335594838671536845094927163154859195956673435087719927540395441 : Int) * 185690548839567646269622719227446592769467878583251557279151033375689584049 = (46325335594838671536845094927163154859195956673435087719927540395441 : Int) * 185690548839567646269622719227446592769467878583251557279151033375689584049 := rfl
  have hBridge19 : (q11EdgeS000G017082P05LogP2 * (q11EdgeS000G017082P05LogY ^ 2)) = q11EdgeS000G017082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P05LogY ^ 2) 2 q11EdgeS000G017082P05LogP2 q11EdgeS000G017082P05LogP3 q11EdgeS000G017082P05LogP2_exact hBridge19
theorem q11EdgeS000G017082P05LogP4_exact : (q11EdgeS000G017082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P05LogP4 := by
  have hBridge1 : q11EdgeS000G017082P05LogP4 = N3.frac (1663762886272238062820201318535366858990266241632318572192424659010866342776120143756358721) (1059383163374650393393330901226559886143713422353045138869581931340020528804767132419733235552449601) := rfl
  have hBridge2 : q11EdgeS000G017082P05LogP3 = N3.frac (46325335594838671536845094927163154859195956673435087719927540395441) (185690548839567646269622719227446592769467878583251557279151033375689584049) := rfl
  have hBridge3 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt4 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge8 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge10 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge9.trans hBridge8
  have hInt11 : (185690548839567646269622719227446592769467878583251557279151033375689584049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1059383163374650393393330901226559886143713422353045138869581931340020528804767132419733235552449601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46325335594838671536845094927163154859195956673435087719927540395441 : Int) * (35914750857360348808081 : Int) * (1059383163374650393393330901226559886143713422353045138869581931340020528804767132419733235552449601 : Int) = (1663762886272238062820201318535366858990266241632318572192424659010866342776120143756358721 : Int) * 185690548839567646269622719227446592769467878583251557279151033375689584049 * 5705100071032333616808849 := rfl
  have hBridge15 : (q11EdgeS000G017082P05LogP3 * (q11EdgeS000G017082P05LogY ^ 2)) = N3.frac (1663762886272238062820201318535366858990266241632318572192424659010866342776120143756358721) (1059383163374650393393330901226559886143713422353045138869581931340020528804767132419733235552449601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1059383163374650393393330901226559886143713422353045138869581931340020528804767132419733235552449601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1059383163374650393393330901226559886143713422353045138869581931340020528804767132419733235552449601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1663762886272238062820201318535366858990266241632318572192424659010866342776120143756358721 : Int) * 1059383163374650393393330901226559886143713422353045138869581931340020528804767132419733235552449601 = (1663762886272238062820201318535366858990266241632318572192424659010866342776120143756358721 : Int) * 1059383163374650393393330901226559886143713422353045138869581931340020528804767132419733235552449601 := rfl
  have hBridge19 : (q11EdgeS000G017082P05LogP3 * (q11EdgeS000G017082P05LogY ^ 2)) = q11EdgeS000G017082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P05LogY ^ 2) 3 q11EdgeS000G017082P05LogP3 q11EdgeS000G017082P05LogP4 q11EdgeS000G017082P05LogP3_exact hBridge19
theorem q11EdgeS000G017082P05LogP5_exact : (q11EdgeS000G017082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P05LogP5 := by
  have hBridge1 : q11EdgeS000G017082P05LogP5 = N3.frac (59753629546190190474977450484998136830272746716603693758897957428456464733383075235155222052666432136177019624401) (6043886960619176248206772277780792287891247184555787096790922372135982187803543577099221028083627838440380932101450523319249) := rfl
  have hBridge2 : q11EdgeS000G017082P05LogP4 = N3.frac (1663762886272238062820201318535366858990266241632318572192424659010866342776120143756358721) (1059383163374650393393330901226559886143713422353045138869581931340020528804767132419733235552449601) := rfl
  have hBridge3 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt4 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge8 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge10 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge9.trans hBridge8
  have hInt11 : (1059383163374650393393330901226559886143713422353045138869581931340020528804767132419733235552449601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6043886960619176248206772277780792287891247184555787096790922372135982187803543577099221028083627838440380932101450523319249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1663762886272238062820201318535366858990266241632318572192424659010866342776120143756358721 : Int) * (35914750857360348808081 : Int) * (6043886960619176248206772277780792287891247184555787096790922372135982187803543577099221028083627838440380932101450523319249 : Int) = (59753629546190190474977450484998136830272746716603693758897957428456464733383075235155222052666432136177019624401 : Int) * 1059383163374650393393330901226559886143713422353045138869581931340020528804767132419733235552449601 * 5705100071032333616808849 := rfl
  have hBridge15 : (q11EdgeS000G017082P05LogP4 * (q11EdgeS000G017082P05LogY ^ 2)) = N3.frac (59753629546190190474977450484998136830272746716603693758897957428456464733383075235155222052666432136177019624401) (6043886960619176248206772277780792287891247184555787096790922372135982187803543577099221028083627838440380932101450523319249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6043886960619176248206772277780792287891247184555787096790922372135982187803543577099221028083627838440380932101450523319249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6043886960619176248206772277780792287891247184555787096790922372135982187803543577099221028083627838440380932101450523319249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59753629546190190474977450484998136830272746716603693758897957428456464733383075235155222052666432136177019624401 : Int) * 6043886960619176248206772277780792287891247184555787096790922372135982187803543577099221028083627838440380932101450523319249 = (59753629546190190474977450484998136830272746716603693758897957428456464733383075235155222052666432136177019624401 : Int) * 6043886960619176248206772277780792287891247184555787096790922372135982187803543577099221028083627838440380932101450523319249 := rfl
  have hBridge19 : (q11EdgeS000G017082P05LogP4 * (q11EdgeS000G017082P05LogY ^ 2)) = q11EdgeS000G017082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P05LogY ^ 2) 4 q11EdgeS000G017082P05LogP4 q11EdgeS000G017082P05LogP5 q11EdgeS000G017082P05LogP4_exact hBridge19
theorem q11EdgeS000G017082P05LogP6_exact : (q11EdgeS000G017082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P05LogP6 := by
  have hBridge1 : q11EdgeS000G017082P05LogP6 = N3.frac (2146036717974426813631672886933954383906062667662180978234212115267667150517909844709360090355793575753597191287311896563332846653584481) (34480979928339857342626629635903728356699615773010924166857830441974636755011426513383456579448499200438102852758487169238588676380008796910635234401) := rfl
  have hBridge2 : q11EdgeS000G017082P05LogP5 = N3.frac (59753629546190190474977450484998136830272746716603693758897957428456464733383075235155222052666432136177019624401) (6043886960619176248206772277780792287891247184555787096790922372135982187803543577099221028083627838440380932101450523319249) := rfl
  have hBridge3 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hInt4 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge8 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge10 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge9.trans hBridge8
  have hInt11 : (6043886960619176248206772277780792287891247184555787096790922372135982187803543577099221028083627838440380932101450523319249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34480979928339857342626629635903728356699615773010924166857830441974636755011426513383456579448499200438102852758487169238588676380008796910635234401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59753629546190190474977450484998136830272746716603693758897957428456464733383075235155222052666432136177019624401 : Int) * (35914750857360348808081 : Int) * (34480979928339857342626629635903728356699615773010924166857830441974636755011426513383456579448499200438102852758487169238588676380008796910635234401 : Int) = (2146036717974426813631672886933954383906062667662180978234212115267667150517909844709360090355793575753597191287311896563332846653584481 : Int) * 6043886960619176248206772277780792287891247184555787096790922372135982187803543577099221028083627838440380932101450523319249 * 5705100071032333616808849 := rfl
  have hBridge15 : (q11EdgeS000G017082P05LogP5 * (q11EdgeS000G017082P05LogY ^ 2)) = N3.frac (2146036717974426813631672886933954383906062667662180978234212115267667150517909844709360090355793575753597191287311896563332846653584481) (34480979928339857342626629635903728356699615773010924166857830441974636755011426513383456579448499200438102852758487169238588676380008796910635234401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34480979928339857342626629635903728356699615773010924166857830441974636755011426513383456579448499200438102852758487169238588676380008796910635234401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34480979928339857342626629635903728356699615773010924166857830441974636755011426513383456579448499200438102852758487169238588676380008796910635234401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2146036717974426813631672886933954383906062667662180978234212115267667150517909844709360090355793575753597191287311896563332846653584481 : Int) * 34480979928339857342626629635903728356699615773010924166857830441974636755011426513383456579448499200438102852758487169238588676380008796910635234401 = (2146036717974426813631672886933954383906062667662180978234212115267667150517909844709360090355793575753597191287311896563332846653584481 : Int) * 34480979928339857342626629635903728356699615773010924166857830441974636755011426513383456579448499200438102852758487169238588676380008796910635234401 := rfl
  have hBridge19 : (q11EdgeS000G017082P05LogP5 * (q11EdgeS000G017082P05LogY ^ 2)) = q11EdgeS000G017082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P05LogY ^ 2) 5 q11EdgeS000G017082P05LogP5 q11EdgeS000G017082P05LogP6 q11EdgeS000G017082P05LogP5_exact hBridge19
def q11EdgeS000G017082P05LogPositive : QI := ⟨((936966460329 : Rat) / 1099511627776), ((936966460331 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G017082P05LogPositive_exact : logPos q11EdgeS000G017082P05LogArgument q11EdgeS000G017082P05LogK = q11EdgeS000G017082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082P05LogArgument q11EdgeS000G017082P05LogK q11EdgeS000G017082P05LogDown q11EdgeS000G017082P05LogUp q11EdgeS000G017082P05LogY q11EdgeS000G017082P05LogH0 q11EdgeS000G017082P05LogP6 q11EdgeS000G017082P05LogPositive
    q11EdgeS000G017082P05LogDown_exact q11EdgeS000G017082P05LogUp_exact q11EdgeS000G017082P05LogY_exact q11EdgeS000G017082P05LogH0_exact q11EdgeS000G017082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P05LogDown = N3.frac (1289023503017) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082P05LogUp = N3.frac (644511751509) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G017082P05LogY = N3.frac (189511875241) (2388535130793) := rfl
  have hBridge7 : q11EdgeS000G017082P05LogH0 = N3.frac (37012662955361537428588625695157902652295408247492926957812816260331423839586171899839953219480176138830371684545353695092276) (36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855) := rfl
  have hBridge8 : q11EdgeS000G017082P05LogP6 = N3.frac (2146036717974426813631672886933954383906062667662180978234212115267667150517909844709360090355793575753597191287311896563332846653584481) (34480979928339857342626629635903728356699615773010924166857830441974636755011426513383456579448499200438102852758487169238588676380008796910635234401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289023503017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289023503016 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388535130793 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388535130792 rfl
  have hInt15 : (0 : Int) * 2388535130793 ≤ (189511875241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189511875241 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G017082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189511875241 : Int) * (37012662955361537428588625695157902652295408247492926957812816260331423839586171899839953219480176138830371684545353695092276 : Int) * (88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015 : Int) = (7014339164333658033216639579452411345237030410076042024658948105358784971999547806151249162397403431294726494343218077270545763294738516 : Int) * 2388535130793 * 36934864759339410405708052808660397314890955016729810035944525607497668925466099637828572949399947901580105696175530975839855 := rfl
  have hBridge21 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogH0) = N3.frac (7014339164333658033216639579452411345237030410076042024658948105358784971999547806151249162397403431294726494343218077270545763294738516) (88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7014339164333658033216639579452411345237030410076042024658948105358784971999547806151249162397403431294726494343218077270545763294738516 : Int) * (88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015 : Int) = (14028678328667316066433279158904822690474060820152084049317896210717569943999095612302498324794806862589452988686436154541091526589477032 : Int) * 1 * 88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogH0)) = N3.frac (14028678328667316066433279158904822690474060820152084049317896210717569943999095612302498324794806862589452988686436154541091526589477032) (88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34480979928339857342626629635903728356699615773010924166857830441974636755011426513383456579448499200438102852758487169238588676380008796910635234401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82359031903008048925225658231558081779225859718201493554303572590558105998819882725353862425955457433525979920314279571618104730360053061499434703932706748009993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189511875241 : Int) * (2146036717974426813631672886933954383906062667662180978234212115267667150517909844709360090355793575753597191287311896563332846653584481 : Int) * (82359031903008048925225658231558081779225859718201493554303572590558105998819882725353862425955457433525979920314279571618104730360053061499434703932706748009993 : Int) = (406699442759374676533450750274749862209590766537522886681085342866536848350064099026645933348451639429764993472209064327765431090171486508725734921 : Int) * 2388535130793 * 34480979928339857342626629635903728356699615773010924166857830441974636755011426513383456579448499200438102852758487169238588676380008796910635234401 := rfl
  have hBridge31 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogP6) = N3.frac (406699442759374676533450750274749862209590766537522886681085342866536848350064099026645933348451639429764993472209064327765431090171486508725734921) (82359031903008048925225658231558081779225859718201493554303572590558105998819882725353862425955457433525979920314279571618104730360053061499434703932706748009993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388535130793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189511875241 : Int) * (189511875241 : Int) * (5705100071032333616808849 : Int) = (35914750857360348808081 : Int) * 2388535130793 * 2388535130793 := rfl
  have hBridge36 : (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) = N3.frac (35914750857360348808081) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G017082P05LogY ^ 2) = (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogY) := pow_two q11EdgeS000G017082P05LogY
  have hBridge38 : (q11EdgeS000G017082P05LogY ^ 2) = N3.frac (35914750857360348808081) (5705100071032333616808849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5705100071032333616808849 - (35914750857360348808081 : Int) * 1) * (5705100071032333616808849 : Int) = (5669185320174973268000768 : Int) * 1 * 5705100071032333616808849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G017082P05LogY ^ 2)) = N3.frac (5669185320174973268000768) (5705100071032333616808849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82359031903008048925225658231558081779225859718201493554303572590558105998819882725353862425955457433525979920314279571618104730360053061499434703932706748009993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5705100071032333616808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81840565254777162399367900959749232733138367769425117634654817695940447124403305063466726508290514091155752280968579993923258873818320510336679135722648398462976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5669185320174973268000768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (406699442759374676533450750274749862209590766537522886681085342866536848350064099026645933348451639429764993472209064327765431090171486508725734921 : Int) * 5705100071032333616808849 * (81840565254777162399367900959749232733138367769425117634654817695940447124403305063466726508290514091155752280968579993923258873818320510336679135722648398462976 : Int) = (406699442759374676533450750274749862209590766537522886681085342866536848350064099026645933348451639429764993472209064327765431090171486508725734921 : Int) * 82359031903008048925225658231558081779225859718201493554303572590558105998819882725353862425955457433525979920314279571618104730360053061499434703932706748009993 * (5669185320174973268000768 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogP6) / ((1 : Rat) - (q11EdgeS000G017082P05LogY ^ 2))) = N3.frac (406699442759374676533450750274749862209590766537522886681085342866536848350064099026645933348451639429764993472209064327765431090171486508725734921) (81840565254777162399367900959749232733138367769425117634654817695940447124403305063466726508290514091155752280968579993923258873818320510336679135722648398462976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81840565254777162399367900959749232733138367769425117634654817695940447124403305063466726508290514091155752280968579993923258873818320510336679135722648398462976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40920282627388581199683950479874616366569183884712558817327408847970223562201652531733363254145257045577876140484289996961629436909160255168339567861324199231488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (406699442759374676533450750274749862209590766537522886681085342866536848350064099026645933348451639429764993472209064327765431090171486508725734921 : Int) * (40920282627388581199683950479874616366569183884712558817327408847970223562201652531733363254145257045577876140484289996961629436909160255168339567861324199231488 : Int) = (406699442759374676533450750274749862209590766537522886681085342866536848350064099026645933348451639429764993472209064327765431090171486508725734921 : Int) * 1 * 81840565254777162399367900959749232733138367769425117634654817695940447124403305063466726508290514091155752280968579993923258873818320510336679135722648398462976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogP6) / ((1 : Rat) - (q11EdgeS000G017082P05LogY ^ 2)))) = N3.frac (406699442759374676533450750274749862209590766537522886681085342866536848350064099026645933348451639429764993472209064327765431090171486508725734921) (40920282627388581199683950479874616366569183884712558817327408847970223562201652531733363254145257045577876140484289996961629436909160255168339567861324199231488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G017082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G017082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G017082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G017082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644511751509 : Int) * 1099511627776 - (1289023503017 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G017082P05LogUp - q11EdgeS000G017082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289023503017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289023503017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289023503017 : Int) = (1 : Int) * 1099511627776 * (1289023503017 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G017082P05LogUp - q11EdgeS000G017082P05LogDown) / q11EdgeS000G017082P05LogDown) = N3.frac (1) (1289023503017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40920282627388581199683950479874616366569183884712558817327408847970223562201652531733363254145257045577876140484289996961629436909160255168339567861324199231488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((14028678328667316066433279158904822690474060820152084049317896210717569943999095612302498324794806862589452988686436154541091526589477032 : Int) * 40920282627388581199683950479874616366569183884712558817327408847970223562201652531733363254145257045577876140484289996961629436909160255168339567861324199231488 - (406699442759374676533450750274749862209590766537522886681085342866536848350064099026645933348451639429764993472209064327765431090171486508725734921 : Int) * 88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015) * (2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840 : Int) = (357890297590496503482997969553355102598987911233129340353352460859342734394218124617623237823891526311467608448145034357796118463469746289077314268707825909201937 : Int) * 88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015 * 40920282627388581199683950479874616366569183884712558817327408847970223562201652531733363254145257045577876140484289996961629436909160255168339567861324199231488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogP6) / ((1 : Rat) - (q11EdgeS000G017082P05LogY ^ 2))))) = N3.frac (357890297590496503482997969553355102598987911233129340353352460859342734394218124617623237823891526311467608448145034357796118463469746289077314268707825909201937) (2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G017082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (214635424090039440725576141013441457763796340337676118369389294303737859336957062649281976602362550497701948902762980445183717635155087855745189307439120384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((357890297590496503482997969553355102598987911233129340353352460859342734394218124617623237823891526311467608448145034357796118463469746289077314268707825909201937 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840) * (214635424090039440725576141013441457763796340337676118369389294303737859336957062649281976602362550497701948902762980445183717635155087855745189307439120384000000000000000000000 : Int) = (182905017546603616827224297401880919620153853319781145805988020125455155724590592002239347615480685374505035774800684533978442467411450628960692991811101903660134288305529746753 : Int) * 2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogP6) / ((1 : Rat) - (q11EdgeS000G017082P05LogY ^ 2))))) + ((q11EdgeS000G017082P05LogK : Rat) * L2.lo)) = N3.frac (182905017546603616827224297401880919620153853319781145805988020125455155724590592002239347615480685374505035774800684533978442467411450628960692991811101903660134288305529746753) (214635424090039440725576141013441457763796340337676118369389294303737859336957062649281976602362550497701948902762980445183717635155087855745189307439120384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40920282627388581199683950479874616366569183884712558817327408847970223562201652531733363254145257045577876140484289996961629436909160255168339567861324199231488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((14028678328667316066433279158904822690474060820152084049317896210717569943999095612302498324794806862589452988686436154541091526589477032 : Int) * 40920282627388581199683950479874616366569183884712558817327408847970223562201652531733363254145257045577876140484289996961629436909160255168339567861324199231488 + (406699442759374676533450750274749862209590766537522886681085342866536848350064099026645933348451639429764993472209064327765431090171486508725734921 : Int) * 88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015) * (2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840 : Int) = (357890297590541240421701500767773782181518133717972395337671588376877653781933443670941744874784457364135938128482308507078061460545800486497233132223785740043247 : Int) * 88220222028770525101677389109107013103642413247417416317346801503196782428330782066928440420207546331968023650381386199263870985447155015 * 40920282627388581199683950479874616366569183884712558817327408847970223562201652531733363254145257045577876140484289996961629436909160255168339567861324199231488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogP6) / ((1 : Rat) - (q11EdgeS000G017082P05LogY ^ 2))))) = N3.frac (357890297590541240421701500767773782181518133717972395337671588376877653781933443670941744874784457364135938128482308507078061460545800486497233132223785740043247) (2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289023503017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((357890297590541240421701500767773782181518133717972395337671588376877653781933443670941744874784457364135938128482308507078061460545800486497233132223785740043247 : Int) * 1289023503017 + (1 : Int) * 2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840) * (2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840 : Int) = (357890297592287225300362545804627062513650757473952933506189002590455582193846610713419299335266018151588703917284288302567486522882751058740038587343661070582767 : Int) * 2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840 * 1289023503017 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogP6) / ((1 : Rat) - (q11EdgeS000G017082P05LogY ^ 2))))) + ((q11EdgeS000G017082P05LogUp - q11EdgeS000G017082P05LogDown) / q11EdgeS000G017082P05LogDown)) = N3.frac (357890297592287225300362545804627062513650757473952933506189002590455582193846610713419299335266018151588703917284288302567486522882751058740038587343661070582767) (2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G017082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214635424090039440725576141013441457763796340337676118369389294303737859336957062649281976602362550497701948902762980445183717635155087855745189307439120384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((357890297592287225300362545804627062513650757473952933506189002590455582193846610713419299335266018151588703917284288302567486522882751058740038587343661070582767 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840) * (214635424090039440725576141013441457763796340337676118369389294303737859336957062649281976602362550497701948902762980445183717635155087855745189307439120384000000000000000000000 : Int) = (182905017546774393367943824817707558021246903658260826539954642177149266455198720891555374666194756908601413190278174299362940228865044905340813644740964782022321547620293085887 : Int) * 2250615544506371965982617276393103900161305113659190734953007486638362295921090889245334978977989137506783187726635949832889619030003814034258676232372830957731840 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogP6) / ((1 : Rat) - (q11EdgeS000G017082P05LogY ^ 2))))) + ((q11EdgeS000G017082P05LogUp - q11EdgeS000G017082P05LogDown) / q11EdgeS000G017082P05LogDown)) + ((q11EdgeS000G017082P05LogK : Rat) * L2.hi)) = N3.frac (182905017546774393367943824817707558021246903658260826539954642177149266455198720891555374666194756908601413190278174299362940228865044905340813644740964782022321547620293085887) (214635424090039440725576141013441457763796340337676118369389294303737859336957062649281976602362550497701948902762980445183717635155087855745189307439120384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (214635424090039440725576141013441457763796340337676118369389294303737859336957062649281976602362550497701948902762980445183717635155087855745189307439120384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936966460329 : Int) * 214635424090039440725576141013441457763796340337676118369389294303737859336957062649281976602362550497701948902762980445183717635155087855745189307439120384000000000000000000000 ≤ (182905017546603616827224297401880919620153853319781145805988020125455155724590592002239347615480685374505035774800684533978442467411450628960692991811101903660134288305529746753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205954115304487483660412084065166107754715859013181106894141346779804679202843363321235634229835742793558818131672729920452593037445966585968518543775337277564292674380080611328 rfl
  have hInt114 : (182905017546603616827224297401880919620153853319781145805988020125455155724590592002239347615480685374505035774800684533978442467411450628960692991811101903660134288305529746753 : Int) * 1099511627776 < ((936966460329 : Int)+1) * 214635424090039440725576141013441457763796340337676118369389294303737859336957062649281976602362550497701948902762980445183717635155087855745189307439120384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8681308785551957065164056948275350009080481324495011475247947523933180134113699328046342372526807704143130771090250524731124597709121269776670763663783106435707325619919388671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogP6) / ((1 : Rat) - (q11EdgeS000G017082P05LogY ^ 2))))) + ((q11EdgeS000G017082P05LogK : Rat) * L2.lo))) = N3.frac (936966460329) 1099511627776 := root129_rdn_cert (936966460329 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (214635424090039440725576141013441457763796340337676118369389294303737859336957062649281976602362550497701948902762980445183717635155087855745189307439120384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936966460331 : Int)-1) * 214635424090039440725576141013441457763796340337676118369389294303737859336957062649281976602362550497701948902762980445183717635155087855745189307439120384000000000000000000000 < (182905017546774393367943824817707558021246903658260826539954642177149266455198720891555374666194756908601413190278174299362940228865044905340813644740964782022321547620293085887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179089483486929978179841956059694405293821051579932013835120560319799241335362138487830953230286609652355497453199221687338466110874166760412806184821419270467950033813542797311 rfl
  have hInt118 : (182905017546774393367943824817707558021246903658260826539954642177149266455198720891555374666194756908601413190278174299362940228865044905340813644740964782022321547620293085887 : Int) * 1099511627776 ≤ (936966460331 : Int) * 214635424090039440725576141013441457763796340337676118369389294303737859336957062649281976602362550497701948902762980445183717635155087855745189307439120384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35545940603109462545734184953747052469975288757744104534268733983938618001594924161451023372075940845346451449563758757845251524280921095332383122617701113532049966186457202688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogP6) / ((1 : Rat) - (q11EdgeS000G017082P05LogY ^ 2))))) + ((q11EdgeS000G017082P05LogUp - q11EdgeS000G017082P05LogDown) / q11EdgeS000G017082P05LogDown)) + ((q11EdgeS000G017082P05LogK : Rat) * L2.hi))) = N3.frac (936966460331) 1099511627776 := root129_rup_cert (936966460331 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G017082P05LogPositive.lo = N3.frac (936966460329) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G017082P05LogPositive.hi = N3.frac (936966460331) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936966460329 : Int) * 1099511627776 = (936966460329 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogP6) / ((1 : Rat) - (q11EdgeS000G017082P05LogY ^ 2))))) + ((q11EdgeS000G017082P05LogK : Rat) * L2.lo))) = q11EdgeS000G017082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936966460331 : Int) * 1099511627776 = (936966460331 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082P05LogY * q11EdgeS000G017082P05LogP6) / ((1 : Rat) - (q11EdgeS000G017082P05LogY ^ 2))))) + ((q11EdgeS000G017082P05LogUp - q11EdgeS000G017082P05LogDown) / q11EdgeS000G017082P05LogDown)) + ((q11EdgeS000G017082P05LogK : Rat) * L2.hi))) = q11EdgeS000G017082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G017082P05LogValue : QI := ⟨((936966460329 : Rat) / 1099511627776), ((936966460331 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G017082P05LogValue_exact : logI q11EdgeS000G017082P05LogArgument = q11EdgeS000G017082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082P05LogArgument q11EdgeS000G017082P05LogK q11EdgeS000G017082P05LogPositive q11EdgeS000G017082P05LogValue q11EdgeS000G017082P05LogK_exact q11EdgeS000G017082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P05LogArgument = N3.frac (916236373178037480711154294098732691634249) (390765778801794872145951760179882006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390765778801794872145951760179882006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390765778801794872145951760179882006249999 rfl
  have hInt7 : (0 : Int) * 390765778801794872145951760179882006250000 < (916236373178037480711154294098732691634249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916236373178037480711154294098732691634248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P05LogPositive.lo = N3.frac (936966460329) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G017082P05LogPositive.hi = N3.frac (936966460331) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G017082P05LogValue.lo = N3.frac (936966460329) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G017082P05LogValue.hi = N3.frac (936966460331) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (936966460329 : Int) * 1099511627776 = (936966460329 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G017082P05LogPositive.lo = q11EdgeS000G017082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (936966460331 : Int) * 1099511627776 = (936966460331 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G017082P05LogPositive.hi = q11EdgeS000G017082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082P05AtanMagnitude : Rat := ((957009549258913766557 : Rat) / 19211866262500000000)
def q11EdgeS000G017082P05AtanReduced : Rat := ((19211866262500000000 : Rat) / 957009549258913766557)
def q11EdgeS000G017082P05AtanRatio : Rat := ((19211866262500000000 : Rat) / 957009549258913766557)
def q11EdgeS000G017082P05AtanDown : Rat := ((22072580533 : Rat) / 1099511627776)
def q11EdgeS000G017082P05AtanUp : Rat := ((11036290267 : Rat) / 549755813888)
def q11EdgeS000G017082P05AtanIndex : Nat := 0
theorem q11EdgeS000G017082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082P05AtanArgument = q11EdgeS000G017082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082P05AtanArgument = N3.frac (957009549258913766557) (19211866262500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19211866262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19211866262499999999 rfl
  have hInt5 : (0 : Int) * 19211866262500000000 ≤ (957009549258913766557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957009549258913766557 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082P05AtanMagnitude = N3.frac (957009549258913766557) (19211866262500000000) := rfl
  have hInt8 : (19211866262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19211866262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (957009549258913766557 : Int) * 19211866262500000000 = (957009549258913766557 : Int) * 19211866262500000000 := rfl
  have hBridge11 : q11EdgeS000G017082P05AtanArgument = q11EdgeS000G017082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082P05AtanMagnitude = q11EdgeS000G017082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G017082P05AtanMagnitude = N3.frac (957009549258913766557) (19211866262500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19211866262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19211866262499999999 rfl
  have hInt5 : (1 : Int) * 19211866262500000000 < (957009549258913766557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937797682996413766556 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (19211866262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (957009549258913766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (957009549258913766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 19211866262500000000 * (957009549258913766557 : Int) = (19211866262500000000 : Int) * 1 * (957009549258913766557 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082P05AtanMagnitude) = N3.frac (19211866262500000000) (957009549258913766557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082P05AtanReduced = N3.frac (19211866262500000000) (957009549258913766557) := rfl
  have hInt14 : (957009549258913766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (957009549258913766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (19211866262500000000 : Int) * 957009549258913766557 = (19211866262500000000 : Int) * 957009549258913766557 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082P05AtanMagnitude) = q11EdgeS000G017082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082P05AtanIndex_exact : atIdx q11EdgeS000G017082P05AtanReduced = q11EdgeS000G017082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G017082P05AtanReduced = N3.frac (19211866262500000000) (957009549258913766557) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (957009549258913766557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957009549258913766556 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (19211866262500000000 : Int) * 8 < (1 : Int) * 957009549258913766557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803314619158913766556 rfl
  have hBridge13 : q11EdgeS000G017082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082P05AtanIndex]
theorem q11EdgeS000G017082P05AtanRatio_exact : (q11EdgeS000G017082P05AtanReduced - (q11EdgeS000G017082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082P05AtanReduced * ((q11EdgeS000G017082P05AtanIndex : Rat) / 4)) = q11EdgeS000G017082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G017082P05AtanReduced = N3.frac (19211866262500000000) (957009549258913766557) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (957009549258913766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (957009549258913766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((19211866262500000000 : Int) * 1 - (0 : Int) * 957009549258913766557) * (957009549258913766557 : Int) = (19211866262500000000 : Int) * 957009549258913766557 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082P05AtanReduced - ((q11EdgeS000G017082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (19211866262500000000) (957009549258913766557) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (957009549258913766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19211866262500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 957009549258913766557 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082P05AtanReduced * ((q11EdgeS000G017082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082P05AtanReduced * ((q11EdgeS000G017082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957009549258913766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (957009549258913766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (19211866262500000000 : Int) * 1 * (957009549258913766557 : Int) = (19211866262500000000 : Int) * 957009549258913766557 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P05AtanReduced - ((q11EdgeS000G017082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P05AtanReduced * ((q11EdgeS000G017082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (19211866262500000000) (957009549258913766557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082P05AtanRatio = N3.frac (19211866262500000000) (957009549258913766557) := rfl
  have hInt35 : (957009549258913766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (957009549258913766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (19211866262500000000 : Int) * 957009549258913766557 = (19211866262500000000 : Int) * 957009549258913766557 := rfl
  have hBridge38 : ((q11EdgeS000G017082P05AtanReduced - ((q11EdgeS000G017082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P05AtanReduced * ((q11EdgeS000G017082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082P05AtanDown_exact : rdn q11EdgeS000G017082P05AtanRatio = q11EdgeS000G017082P05AtanDown := by
  have hBridge1 : q11EdgeS000G017082P05AtanRatio = N3.frac (19211866262500000000) (957009549258913766557) := rfl
  have hInt2 : 0 < (957009549258913766557 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22072580533 : Int) * 957009549258913766557 ≤ (19211866262500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28787726768255365119 rfl
  have hInt4 : (19211866262500000000 : Int) * 1099511627776 < ((22072580533 : Int)+1) * 957009549258913766557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928221822490658401437 rfl
  have hBridge5 : (rdn q11EdgeS000G017082P05AtanRatio) = N3.frac (22072580533) 1099511627776 := root129_rdn_cert (22072580533 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22072580533 : Int) * 1099511627776 = (22072580533 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082P05AtanRatio) = q11EdgeS000G017082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082P05AtanUp_exact : rup q11EdgeS000G017082P05AtanRatio = q11EdgeS000G017082P05AtanUp := by
  have hBridge1 : q11EdgeS000G017082P05AtanRatio = N3.frac (19211866262500000000) (957009549258913766557) := rfl
  have hInt2 : 0 < (957009549258913766557 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22072580534 : Int)-1) * 957009549258913766557 < (19211866262500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28787726768255365118 rfl
  have hInt4 : (19211866262500000000 : Int) * 1099511627776 ≤ (22072580534 : Int) * 957009549258913766557 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928221822490658401438 rfl
  have hBridge5 : (rup q11EdgeS000G017082P05AtanRatio) = N3.frac (22072580534) 1099511627776 := root129_rup_cert (22072580534 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P05AtanUp = N3.frac (11036290267) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22072580534 : Int) * 549755813888 = (11036290267 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082P05AtanRatio) = q11EdgeS000G017082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082P05AtanH0 : Rat := ((8946294166971792234539563038246253302048002418481064945699454321573002269446081943444135271459996198337154425654729266221693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G017082P05AtanH1 : Rat := ((2466468659740915525388669221034609171204648666573318396331837771895151272400717190313231055742648923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G017082P05AtanH2 : Rat := ((1224072665611264340466681218171525871049971704842170268988673911459454028813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G017082P05AtanH3 : Rat := ((144643325033485867474568920394303124463719362197519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G017082P05AtanH4 : Rat := ((13293799226458448986691135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G017082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P05AtanP1 : Rat := ((487198811385770564089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082P05AtanP2 : Rat := ((237362681815707641434739124475545256399921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082P05AtanP3 : Rat := ((115642816447951619688342595116653708824220731541176661545036969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082P05AtanP4 : Rat := ((56341042718744867031651686537241214533538186419605055598179389302874604809488806241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082P05AtanP5 : Rat := ((27449289044807422461146454575962197073775474483190421361134973779772496678061296685014028614321793679449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082P05AtanP6 : Rat := ((13373260996014629665702613725484888062702442514261362714047955432907970248341974031640661312314203023440173307026315576706961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082P05AtanH6_exact : hsum (-q11EdgeS000G017082P05AtanDown ^ 2) 6 0 = q11EdgeS000G017082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22072580533 : Int) * (22072580533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05AtanDown ^ 2) = (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) := pow_two q11EdgeS000G017082P05AtanDown
  have hBridge8 : (q11EdgeS000G017082P05AtanDown ^ 2) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P05AtanDown ^ 2)) = N3.frac (-487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082P05AtanH5_exact : hsum (-q11EdgeS000G017082P05AtanDown ^ 2) 5 1 = q11EdgeS000G017082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22072580533 : Int) * (22072580533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05AtanDown ^ 2) = (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) := pow_two q11EdgeS000G017082P05AtanDown
  have hBridge8 : (q11EdgeS000G017082P05AtanDown ^ 2) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P05AtanDown ^ 2)) = N3.frac (-487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-487198811385770564089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH6)) = q11EdgeS000G017082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P05AtanDown ^ 2) 5 0 q11EdgeS000G017082P05AtanH6 q11EdgeS000G017082P05AtanH5 q11EdgeS000G017082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_955add71a51b1279 : q11EdgeS000G017082P05AtanH4 = N3.frac (13293799226458448986691135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanH4_exact : hsum (-q11EdgeS000G017082P05AtanDown ^ 2) 4 2 = q11EdgeS000G017082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22072580533 : Int) * (22072580533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05AtanDown ^ 2) = (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) := pow_two q11EdgeS000G017082P05AtanDown
  have hBridge8 : (q11EdgeS000G017082P05AtanDown ^ 2) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P05AtanDown ^ 2)) = N3.frac (-487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P05AtanH4 = N3.frac (13293799226458448986691135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_955add71a51b1279
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-487198811385770564089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-487198811385770564089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH5) = N3.frac (-487198811385770564089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-487198811385770564089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293799226458448986691135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH5)) = N3.frac (13293799226458448986691135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293799226458448986691135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293799226458448986691135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH5)) = q11EdgeS000G017082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P05AtanDown ^ 2) 4 1 q11EdgeS000G017082P05AtanH5 q11EdgeS000G017082P05AtanH4 q11EdgeS000G017082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7ca6b01000cc306f : q11EdgeS000G017082P05AtanH3 = N3.frac (144643325033485867474568920394303124463719362197519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanH3_exact : hsum (-q11EdgeS000G017082P05AtanDown ^ 2) 3 3 = q11EdgeS000G017082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22072580533 : Int) * (22072580533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05AtanDown ^ 2) = (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) := pow_two q11EdgeS000G017082P05AtanDown
  have hBridge8 : (q11EdgeS000G017082P05AtanDown ^ 2) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P05AtanDown ^ 2)) = N3.frac (-487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P05AtanH3 = N3.frac (144643325033485867474568920394303124463719362197519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ca6b01000cc306f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P05AtanH4 = N3.frac (13293799226458448986691135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_955add71a51b1279
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-487198811385770564089 : Int) * (13293799226458448986691135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6476723181931632513696863515556354602565651015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH4) = N3.frac (-6476723181931632513696863515556354602565651015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6476723181931632513696863515556354602565651015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144643325033485867474568920394303124463719362197519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH4)) = N3.frac (144643325033485867474568920394303124463719362197519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144643325033485867474568920394303124463719362197519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144643325033485867474568920394303124463719362197519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH4)) = q11EdgeS000G017082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P05AtanDown ^ 2) 3 2 q11EdgeS000G017082P05AtanH4 q11EdgeS000G017082P05AtanH3 q11EdgeS000G017082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5d3935f5d958ac5c : q11EdgeS000G017082P05AtanH2 = N3.frac (1224072665611264340466681218171525871049971704842170268988673911459454028813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanH2_exact : hsum (-q11EdgeS000G017082P05AtanDown ^ 2) 2 4 = q11EdgeS000G017082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22072580533 : Int) * (22072580533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05AtanDown ^ 2) = (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) := pow_two q11EdgeS000G017082P05AtanDown
  have hBridge8 : (q11EdgeS000G017082P05AtanDown ^ 2) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P05AtanDown ^ 2)) = N3.frac (-487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P05AtanH2 = N3.frac (1224072665611264340466681218171525871049971704842170268988673911459454028813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5d3935f5d958ac5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P05AtanH3 = N3.frac (144643325033485867474568920394303124463719362197519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ca6b01000cc306f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-487198811385770564089 : Int) * (144643325033485867474568920394303124463719362197519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-70470056031199986908789968663332083694927138526733797919837207266295191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH3) = N3.frac (-70470056031199986908789968663332083694927138526733797919837207266295191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-70470056031199986908789968663332083694927138526733797919837207266295191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224072665611264340466681218171525871049971704842170268988673911459454028813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH3)) = N3.frac (1224072665611264340466681218171525871049971704842170268988673911459454028813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224072665611264340466681218171525871049971704842170268988673911459454028813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224072665611264340466681218171525871049971704842170268988673911459454028813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH3)) = q11EdgeS000G017082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P05AtanDown ^ 2) 2 3 q11EdgeS000G017082P05AtanH3 q11EdgeS000G017082P05AtanH2 q11EdgeS000G017082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6f0dfb1183515771 : q11EdgeS000G017082P05AtanH1 = N3.frac (2466468659740915525388669221034609171204648666573318396331837771895151272400717190313231055742648923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanH1_exact : hsum (-q11EdgeS000G017082P05AtanDown ^ 2) 1 5 = q11EdgeS000G017082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22072580533 : Int) * (22072580533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05AtanDown ^ 2) = (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) := pow_two q11EdgeS000G017082P05AtanDown
  have hBridge8 : (q11EdgeS000G017082P05AtanDown ^ 2) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P05AtanDown ^ 2)) = N3.frac (-487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P05AtanH1 = N3.frac (2466468659740915525388669221034609171204648666573318396331837771895151272400717190313231055742648923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f0dfb1183515771
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P05AtanH2 = N3.frac (1224072665611264340466681218171525871049971704842170268988673911459454028813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5d3935f5d958ac5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-487198811385770564089 : Int) * (1224072665611264340466681218171525871049971704842170268988673911459454028813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-596366747735619777580849591223521161475056748615552956995285139512510875922644963290154669096357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH2) = N3.frac (-596366747735619777580849591223521161475056748615552956995285139512510875922644963290154669096357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-596366747735619777580849591223521161475056748615552956995285139512510875922644963290154669096357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466468659740915525388669221034609171204648666573318396331837771895151272400717190313231055742648923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH2)) = N3.frac (2466468659740915525388669221034609171204648666573318396331837771895151272400717190313231055742648923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466468659740915525388669221034609171204648666573318396331837771895151272400717190313231055742648923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466468659740915525388669221034609171204648666573318396331837771895151272400717190313231055742648923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH2)) = q11EdgeS000G017082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P05AtanDown ^ 2) 1 4 q11EdgeS000G017082P05AtanH2 q11EdgeS000G017082P05AtanH1 q11EdgeS000G017082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b0df697c46b43e17 : q11EdgeS000G017082P05AtanH0 = N3.frac (8946294166971792234539563038246253302048002418481064945699454321573002269446081943444135271459996198337154425654729266221693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanH0_exact : hsum (-q11EdgeS000G017082P05AtanDown ^ 2) 0 6 = q11EdgeS000G017082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22072580533 : Int) * (22072580533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P05AtanDown ^ 2) = (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) := pow_two q11EdgeS000G017082P05AtanDown
  have hBridge8 : (q11EdgeS000G017082P05AtanDown ^ 2) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P05AtanDown ^ 2)) = N3.frac (-487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P05AtanH0 = N3.frac (8946294166971792234539563038246253302048002418481064945699454321573002269446081943444135271459996198337154425654729266221693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b0df697c46b43e17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P05AtanH1 = N3.frac (2466468659740915525388669221034609171204648666573318396331837771895151272400717190313231055742648923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f0dfb1183515771
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-487198811385770564089 : Int) * (2466468659740915525388669221034609171204648666573318396331837771895151272400717190313231055742648923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1201660599346028618196892744182842504428153672194526258780348840341740842272795947585877655681387588250065230840798326147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH1) = N3.frac (-1201660599346028618196892744182842504428153672194526258780348840341740842272795947585877655681387588250065230840798326147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1201660599346028618196892744182842504428153672194526258780348840341740842272795947585877655681387588250065230840798326147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946294166971792234539563038246253302048002418481064945699454321573002269446081943444135271459996198337154425654729266221693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH1)) = N3.frac (8946294166971792234539563038246253302048002418481064945699454321573002269446081943444135271459996198337154425654729266221693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946294166971792234539563038246253302048002418481064945699454321573002269446081943444135271459996198337154425654729266221693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946294166971792234539563038246253302048002418481064945699454321573002269446081943444135271459996198337154425654729266221693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P05AtanDown ^ 2)) * q11EdgeS000G017082P05AtanH1)) = q11EdgeS000G017082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P05AtanDown ^ 2) 0 5 q11EdgeS000G017082P05AtanH1 q11EdgeS000G017082P05AtanH0 q11EdgeS000G017082P05AtanH1_exact hBridge33
theorem q11EdgeS000G017082P05AtanP0_exact : (q11EdgeS000G017082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G017082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8f57bbced2bfdabe : q11EdgeS000G017082P05AtanP1 = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanP1_exact : (q11EdgeS000G017082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G017082P05AtanP1 = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f57bbced2bfdabe
  have hBridge2 : q11EdgeS000G017082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22072580533 : Int) * (22072580533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P05AtanDown ^ 2) = (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) := pow_two q11EdgeS000G017082P05AtanDown
  have hBridge10 : (q11EdgeS000G017082P05AtanDown ^ 2) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (487198811385770564089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P05AtanP0 * (q11EdgeS000G017082P05AtanDown ^ 2)) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (487198811385770564089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (487198811385770564089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P05AtanP0 * (q11EdgeS000G017082P05AtanDown ^ 2)) = q11EdgeS000G017082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P05AtanDown ^ 2) 0 q11EdgeS000G017082P05AtanP0 q11EdgeS000G017082P05AtanP1 q11EdgeS000G017082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3dd0b9de543db091 : q11EdgeS000G017082P05AtanP2 = N3.frac (237362681815707641434739124475545256399921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanP2_exact : (q11EdgeS000G017082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G017082P05AtanP2 = N3.frac (237362681815707641434739124475545256399921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3dd0b9de543db091
  have hBridge2 : q11EdgeS000G017082P05AtanP1 = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f57bbced2bfdabe
  have hBridge3 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22072580533 : Int) * (22072580533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P05AtanDown ^ 2) = (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) := pow_two q11EdgeS000G017082P05AtanDown
  have hBridge10 : (q11EdgeS000G017082P05AtanDown ^ 2) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (487198811385770564089 : Int) * (487198811385770564089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (237362681815707641434739124475545256399921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P05AtanP1 * (q11EdgeS000G017082P05AtanDown ^ 2)) = N3.frac (237362681815707641434739124475545256399921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237362681815707641434739124475545256399921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (237362681815707641434739124475545256399921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P05AtanP1 * (q11EdgeS000G017082P05AtanDown ^ 2)) = q11EdgeS000G017082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P05AtanDown ^ 2) 1 q11EdgeS000G017082P05AtanP1 q11EdgeS000G017082P05AtanP2 q11EdgeS000G017082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e475741d410825d9 : q11EdgeS000G017082P05AtanP3 = N3.frac (115642816447951619688342595116653708824220731541176661545036969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanP3_exact : (q11EdgeS000G017082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G017082P05AtanP3 = N3.frac (115642816447951619688342595116653708824220731541176661545036969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e475741d410825d9
  have hBridge2 : q11EdgeS000G017082P05AtanP2 = N3.frac (237362681815707641434739124475545256399921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3dd0b9de543db091
  have hBridge3 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22072580533 : Int) * (22072580533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P05AtanDown ^ 2) = (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) := pow_two q11EdgeS000G017082P05AtanDown
  have hBridge10 : (q11EdgeS000G017082P05AtanDown ^ 2) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (237362681815707641434739124475545256399921 : Int) * (487198811385770564089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (115642816447951619688342595116653708824220731541176661545036969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P05AtanP2 * (q11EdgeS000G017082P05AtanDown ^ 2)) = N3.frac (115642816447951619688342595116653708824220731541176661545036969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115642816447951619688342595116653708824220731541176661545036969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (115642816447951619688342595116653708824220731541176661545036969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P05AtanP2 * (q11EdgeS000G017082P05AtanDown ^ 2)) = q11EdgeS000G017082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P05AtanDown ^ 2) 2 q11EdgeS000G017082P05AtanP2 q11EdgeS000G017082P05AtanP3 q11EdgeS000G017082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_936ab19a791fdc2f : q11EdgeS000G017082P05AtanP4 = N3.frac (56341042718744867031651686537241214533538186419605055598179389302874604809488806241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanP4_exact : (q11EdgeS000G017082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G017082P05AtanP4 = N3.frac (56341042718744867031651686537241214533538186419605055598179389302874604809488806241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_936ab19a791fdc2f
  have hBridge2 : q11EdgeS000G017082P05AtanP3 = N3.frac (115642816447951619688342595116653708824220731541176661545036969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e475741d410825d9
  have hBridge3 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22072580533 : Int) * (22072580533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P05AtanDown ^ 2) = (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) := pow_two q11EdgeS000G017082P05AtanDown
  have hBridge10 : (q11EdgeS000G017082P05AtanDown ^ 2) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115642816447951619688342595116653708824220731541176661545036969 : Int) * (487198811385770564089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (56341042718744867031651686537241214533538186419605055598179389302874604809488806241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P05AtanP3 * (q11EdgeS000G017082P05AtanDown ^ 2)) = N3.frac (56341042718744867031651686537241214533538186419605055598179389302874604809488806241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56341042718744867031651686537241214533538186419605055598179389302874604809488806241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (56341042718744867031651686537241214533538186419605055598179389302874604809488806241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P05AtanP3 * (q11EdgeS000G017082P05AtanDown ^ 2)) = q11EdgeS000G017082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P05AtanDown ^ 2) 3 q11EdgeS000G017082P05AtanP3 q11EdgeS000G017082P05AtanP4 q11EdgeS000G017082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e65a92373c3729af : q11EdgeS000G017082P05AtanP5 = N3.frac (27449289044807422461146454575962197073775474483190421361134973779772496678061296685014028614321793679449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanP5_exact : (q11EdgeS000G017082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G017082P05AtanP5 = N3.frac (27449289044807422461146454575962197073775474483190421361134973779772496678061296685014028614321793679449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e65a92373c3729af
  have hBridge2 : q11EdgeS000G017082P05AtanP4 = N3.frac (56341042718744867031651686537241214533538186419605055598179389302874604809488806241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_936ab19a791fdc2f
  have hBridge3 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22072580533 : Int) * (22072580533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P05AtanDown ^ 2) = (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) := pow_two q11EdgeS000G017082P05AtanDown
  have hBridge10 : (q11EdgeS000G017082P05AtanDown ^ 2) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56341042718744867031651686537241214533538186419605055598179389302874604809488806241 : Int) * (487198811385770564089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (27449289044807422461146454575962197073775474483190421361134973779772496678061296685014028614321793679449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P05AtanP4 * (q11EdgeS000G017082P05AtanDown ^ 2)) = N3.frac (27449289044807422461146454575962197073775474483190421361134973779772496678061296685014028614321793679449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27449289044807422461146454575962197073775474483190421361134973779772496678061296685014028614321793679449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (27449289044807422461146454575962197073775474483190421361134973779772496678061296685014028614321793679449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P05AtanP4 * (q11EdgeS000G017082P05AtanDown ^ 2)) = q11EdgeS000G017082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P05AtanDown ^ 2) 4 q11EdgeS000G017082P05AtanP4 q11EdgeS000G017082P05AtanP5 q11EdgeS000G017082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7c5c67152db70dfa : q11EdgeS000G017082P05AtanP6 = N3.frac (13373260996014629665702613725484888062702442514261362714047955432907970248341974031640661312314203023440173307026315576706961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanP6_exact : (q11EdgeS000G017082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G017082P05AtanP6 = N3.frac (13373260996014629665702613725484888062702442514261362714047955432907970248341974031640661312314203023440173307026315576706961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7c5c67152db70dfa
  have hBridge2 : q11EdgeS000G017082P05AtanP5 = N3.frac (27449289044807422461146454575962197073775474483190421361134973779772496678061296685014028614321793679449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e65a92373c3729af
  have hBridge3 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22072580533 : Int) * (22072580533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487198811385770564089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P05AtanDown ^ 2) = (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanDown) := pow_two q11EdgeS000G017082P05AtanDown
  have hBridge10 : (q11EdgeS000G017082P05AtanDown ^ 2) = N3.frac (487198811385770564089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27449289044807422461146454575962197073775474483190421361134973779772496678061296685014028614321793679449 : Int) * (487198811385770564089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13373260996014629665702613725484888062702442514261362714047955432907970248341974031640661312314203023440173307026315576706961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P05AtanP5 * (q11EdgeS000G017082P05AtanDown ^ 2)) = N3.frac (13373260996014629665702613725484888062702442514261362714047955432907970248341974031640661312314203023440173307026315576706961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13373260996014629665702613725484888062702442514261362714047955432907970248341974031640661312314203023440173307026315576706961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13373260996014629665702613725484888062702442514261362714047955432907970248341974031640661312314203023440173307026315576706961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P05AtanP5 * (q11EdgeS000G017082P05AtanDown ^ 2)) = q11EdgeS000G017082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P05AtanDown ^ 2) 5 q11EdgeS000G017082P05AtanP5 q11EdgeS000G017082P05AtanP6 q11EdgeS000G017082P05AtanP5_exact hBridge19
def q11EdgeS000G017082P05AtanSeries : QI := ⟨((3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227 : Rat) / (45045 * 2 ^ 520)), ((3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G017082P05AtanShifted : QI := ⟨((3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227 : Rat) / (45045 * 2 ^ 520)), ((3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G017082P05AtanPositive : QI := ⟨((4573081729144607104596236716678622818723043486318056477048162702410798037499655279112542708313602553146161783056016170253926761315645751824013617410049386210131672514544436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4573081729147289202302537290227124467119200851262871647078671328281289079361824655192357926982289582364200383879615625970457147052249382311788021902676458920271013730840312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G017082P05AtanValue : QI := ⟨((1705039210021 : Rat) / 1099511627776), ((1705039210023 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_37b6933a71a2cd00 : q11EdgeS000G017082P05AtanSeries.lo = N3.frac (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f8351edb6cc6313 : q11EdgeS000G017082P05AtanSeries.hi = N3.frac (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanSeries_exact : atser q11EdgeS000G017082P05AtanRatio = q11EdgeS000G017082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082P05AtanRatio q11EdgeS000G017082P05AtanDown q11EdgeS000G017082P05AtanUp q11EdgeS000G017082P05AtanH0 q11EdgeS000G017082P05AtanP6 q11EdgeS000G017082P05AtanSeries
    q11EdgeS000G017082P05AtanDown_exact q11EdgeS000G017082P05AtanUp_exact q11EdgeS000G017082P05AtanH0_exact q11EdgeS000G017082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P05AtanDown = N3.frac (22072580533) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082P05AtanUp = N3.frac (11036290267) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G017082P05AtanH0 = N3.frac (8946294166971792234539563038246253302048002418481064945699454321573002269446081943444135271459996198337154425654729266221693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b0df697c46b43e17
  have hBridge7 : q11EdgeS000G017082P05AtanP6 = N3.frac (13373260996014629665702613725484888062702442514261362714047955432907970248341974031640661312314203023440173307026315576706961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7c5c67152db70dfa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22072580533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22072580533 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22072580533 : Int) * (8946294166971792234539563038246253302048002418481064945699454321573002269446081943444135271459996198337154425654729266221693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (197467798472393032836218529336320585094971707213702073549554477527074971830940408997987827165846582575670681746321372980990315374102369 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanH0) = N3.frac (197467798472393032836218529336320585094971707213702073549554477527074971830940408997987827165846582575670681746321372980990315374102369) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22072580533 : Int) * (13373260996014629665702613725484888062702442514261362714047955432907970248341974031640661312314203023440173307026315576706961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (295182380323360705342391809484356346238490016011836929516146946716856051684096231537583186933432710834595312026815285317136735614190213 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanP6) = N3.frac (295182380323360705342391809484356346238490016011836929516146946716856051684096231537583186933432710834595312026815285317136735614190213) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (295182380323360705342391809484356346238490016011836929516146946716856051684096231537583186933432710834595312026815285317136735614190213 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (295182380323360705342391809484356346238490016011836929516146946716856051684096231537583186933432710834595312026815285317136735614190213 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanP6) / (13 : Rat)) = N3.frac (295182380323360705342391809484356346238490016011836929516146946716856051684096231537583186933432710834595312026815285317136735614190213) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((197467798472393032836218529336320585094971707213702073549554477527074971830940408997987827165846582575670681746321372980990315374102369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (295182380323360705342391809484356346238490016011836929516146946716856051684096231537583186933432710834595312026815285317136735614190213 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanH0) - ((q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanP6) / (13 : Rat))) = N3.frac (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((197467798472393032836218529336320585094971707213702073549554477527074971830940408997987827165846582575670681746321372980990315374102369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (295182380323360705342391809484356346238490016011836929516146946716856051684096231537583186933432710834595312026815285317136735614190213 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3103410961504544159529196077863116438249633911300273196438336092084963176955525633346400414163046067922954507647093072121565953304986969440673762782862335990317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanH0) + ((q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanP6) / (13 : Rat))) = N3.frac (3103410961504544159529196077863116438249633911300273196438336092084963176955525633346400414163046067922954507647093072121565953304986969440673762782862335990317) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11036290267 : Int) * 1099511627776 - (22072580533 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082P05AtanUp - q11EdgeS000G017082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3103410961504544159529196077863116438249633911300273196438336092084963176955525633346400414163046067922954507647093072121565953304986969440673762782862335990317 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanH0) + ((q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P05AtanUp - q11EdgeS000G017082P05AtanDown)) = N3.frac (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082P05AtanSeries.lo = N3.frac (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37b6933a71a2cd00
  have hBridge52 : q11EdgeS000G017082P05AtanSeries.hi = N3.frac (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f8351edb6cc6313
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanH0) - ((q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanP6) / (13 : Rat))) = q11EdgeS000G017082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanH0) + ((q11EdgeS000G017082P05AtanDown * q11EdgeS000G017082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P05AtanUp - q11EdgeS000G017082P05AtanDown)) = q11EdgeS000G017082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c2404648c67e185 : q11EdgeS000G017082P05AtanShifted.lo = N3.frac (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02ca586378760ed9 : q11EdgeS000G017082P05AtanShifted.hi = N3.frac (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanShifted_exact : atanS q11EdgeS000G017082P05AtanReduced = q11EdgeS000G017082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082P05AtanReduced q11EdgeS000G017082P05AtanRatio q11EdgeS000G017082P05AtanIndex q11EdgeS000G017082P05AtanSeries q11EdgeS000G017082P05AtanShifted
    q11EdgeS000G017082P05AtanIndex_exact q11EdgeS000G017082P05AtanRatio_exact q11EdgeS000G017082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P05AtanSeries.lo = N3.frac (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37b6933a71a2cd00
  have hBridge5 : q11EdgeS000G017082P05AtanSeries.hi = N3.frac (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f8351edb6cc6313
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082P05AtanSeries.lo) = N3.frac (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082P05AtanSeries.hi) = N3.frac (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082P05AtanShifted.lo = N3.frac (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c2404648c67e185
  have hBridge17 : q11EdgeS000G017082P05AtanShifted.hi = N3.frac (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02ca586378760ed9
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082P05AtanSeries.lo) = q11EdgeS000G017082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082P05AtanSeries.hi) = q11EdgeS000G017082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f8f0594a86774b7a : q11EdgeS000G017082P05AtanPositive.lo = N3.frac (4573081729144607104596236716678622818723043486318056477048162702410798037499655279112542708313602553146161783056016170253926761315645751824013617410049386210131672514544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_501454339d15d114 : q11EdgeS000G017082P05AtanPositive.hi = N3.frac (4573081729147289202302537290227124467119200851262871647078671328281289079361824655192357926982289582364200383879615625970457147052249382311788021902676458920271013730840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P05AtanPositive_exact : atanP q11EdgeS000G017082P05AtanMagnitude = q11EdgeS000G017082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082P05AtanMagnitude q11EdgeS000G017082P05AtanReduced q11EdgeS000G017082P05AtanShifted q11EdgeS000G017082P05AtanPositive
    q11EdgeS000G017082P05AtanReduced_exact q11EdgeS000G017082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P05AtanMagnitude = N3.frac (957009549258913766557) (19211866262500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19211866262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19211866262499999999 rfl
  have hInt7 : (1 : Int) * 19211866262500000000 < (957009549258913766557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937797682996413766556 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082P05AtanShifted.lo = N3.frac (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c2404648c67e185
  have hBridge24 : q11EdgeS000G017082P05AtanShifted.hi = N3.frac (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02ca586378760ed9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3103410961645163322978179947925700485465667087542718799774679717575413902201850503321536756521365256335449503487987476233929714633312423505147303594484176968237 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4573081729144607104596236716678622818723043486318056477048162702410798037499655279112542708313602553146161783056016170253926761315645751824013617410049386210131672514544436807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P05AtanShifted.hi) = N3.frac (4573081729144607104596236716678622818723043486318056477048162702410798037499655279112542708313602553146161783056016170253926761315645751824013617410049386210131672514544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3103410961504544159527150463967475548561611136060546606958903356274001147033978735005652601724875281038399056161644383435482207792641139513426005205055997814227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4573081729147289202302537290227124467119200851262871647078671328281289079361824655192357926982289582364200383879615625970457147052249382311788021902676458920271013730840312249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P05AtanShifted.lo) = N3.frac (4573081729147289202302537290227124467119200851262871647078671328281289079361824655192357926982289582364200383879615625970457147052249382311788021902676458920271013730840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082P05AtanPositive.lo = N3.frac (4573081729144607104596236716678622818723043486318056477048162702410798037499655279112542708313602553146161783056016170253926761315645751824013617410049386210131672514544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8f0594a86774b7a
  have hBridge46 : q11EdgeS000G017082P05AtanPositive.hi = N3.frac (4573081729147289202302537290227124467119200851262871647078671328281289079361824655192357926982289582364200383879615625970457147052249382311788021902676458920271013730840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_501454339d15d114
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4573081729144607104596236716678622818723043486318056477048162702410798037499655279112542708313602553146161783056016170253926761315645751824013617410049386210131672514544436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4573081729144607104596236716678622818723043486318056477048162702410798037499655279112542708313602553146161783056016170253926761315645751824013617410049386210131672514544436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P05AtanShifted.hi) = q11EdgeS000G017082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4573081729147289202302537290227124467119200851262871647078671328281289079361824655192357926982289582364200383879615625970457147052249382311788021902676458920271013730840312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4573081729147289202302537290227124467119200851262871647078671328281289079361824655192357926982289582364200383879615625970457147052249382311788021902676458920271013730840312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P05AtanShifted.lo) = q11EdgeS000G017082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082P05AtanValue_exact : atanI q11EdgeS000G017082P05AtanArgument = q11EdgeS000G017082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082P05AtanArgument q11EdgeS000G017082P05AtanMagnitude q11EdgeS000G017082P05AtanPositive q11EdgeS000G017082P05AtanValue
    q11EdgeS000G017082P05AtanMagnitude_exact q11EdgeS000G017082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P05AtanArgument = N3.frac (957009549258913766557) (19211866262500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19211866262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19211866262499999999 rfl
  have hInt7 : (0 : Int) * 19211866262500000000 ≤ (957009549258913766557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957009549258913766557 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P05AtanPositive.lo = N3.frac (4573081729144607104596236716678622818723043486318056477048162702410798037499655279112542708313602553146161783056016170253926761315645751824013617410049386210131672514544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8f0594a86774b7a
  have hBridge10 : q11EdgeS000G017082P05AtanPositive.hi = N3.frac (4573081729147289202302537290227124467119200851262871647078671328281289079361824655192357926982289582364200383879615625970457147052249382311788021902676458920271013730840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_501454339d15d114
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1705039210021 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4573081729144607104596236716678622818723043486318056477048162702410798037499655279112542708313602553146161783056016170253926761315645751824013617410049386210131672514544436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2253209862680029456142358649656535234548853826399071139213527482995375837329070855047206544924192227469961519910954200772396796376529820672995748687253223360112748749737951232 rfl
  have hInt13 : (4573081729144607104596236716678622818723043486318056477048162702410798037499655279112542708313602553146161783056016170253926761315645751824013617410049386210131672514544436807 : Int) * 1099511627776 < ((1705039210021 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 695787735973604754552523948215448841683118992881125929631969710522431099851900451447131481252214827707272293819564667199807030045658329928747921818015615039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G017082P05AtanPositive.lo) = N3.frac (1705039210021) 1099511627776 := root129_rdn_cert (1705039210021 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1705039210023 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4573081729147289202302537290227124467119200851262871647078671328281289079361824655192357926982289582364200383879615625970457147052249382311788021902676458920271013730840312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2253209878935214838882931965662755192241489018821624882440620691777577828284048324258327654971079585850059496490388185018423513278398021228692184233199265465878453218101428223 rfl
  have hInt17 : (4573081729147289202302537290227124467119200851262871647078671328281289079361824655192357926982289582364200383879615625970457147052249382311788021902676458920271013730840312249 : Int) * 1099511627776 ≤ (1705039210023 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 695787719718419371811950632209228883990483800458572186404876501740229108896922982236010371205327469327174317240130682953780313143790129373051486272069572934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G017082P05AtanPositive.hi) = N3.frac (1705039210023) 1099511627776 := root129_rup_cert (1705039210023 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082P05AtanValue.lo = N3.frac (1705039210021) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G017082P05AtanValue.hi = N3.frac (1705039210023) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705039210021 : Int) * 1099511627776 = (1705039210021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082P05AtanPositive.lo) = q11EdgeS000G017082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705039210023 : Int) * 1099511627776 = (1705039210023 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082P05AtanPositive.hi) = q11EdgeS000G017082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082P05 : EV := ⟨⟨((-114208065337 : Rat) / 137438953472), ((-913664522693 : Rat) / 1099511627776)⟩, ⟨((936966460329 : Rat) / 2199023255552), ((936966460331 : Rat) / 2199023255552)⟩, ⟨((1705039210021 : Rat) / 1099511627776), ((1705039210023 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G017082P05AtU_exact : edge q11EdgeS000G017082P05U q11EdgeS000G017082Y = q11EdgeS000G017082P05 := by
  refine q11Edge082_exact q11EdgeS000G017082P05U q11EdgeS000G017082Y q11EdgeS000G017082P05LogArgument q11EdgeS000G017082P05AtanArgument q11EdgeS000G017082P05LogValue q11EdgeS000G017082P05AtanValue q11EdgeS000G017082P05
    q11EdgeS000G017082P05LogArgument_exact q11EdgeS000G017082P05AtanArgument_exact q11EdgeS000G017082P05LogValue_exact q11EdgeS000G017082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P05U = N3.frac (957009549258913766557) (625112612896104402500) := rfl
  have hBridge5 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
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
  have hInt17 : 0 < (625112612896104402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625112612896104402499 rfl
  have hInt18 : (0 : Int) * 625112612896104402500 ≤ (957009549258913766557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957009549258913766557 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082P05LogValue.lo = N3.frac (936966460329) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G017082P05LogValue.hi = N3.frac (936966460331) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (936966460329 : Int) * (2199023255552 : Int) = (936966460329 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.lo) = N3.frac (936966460329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (936966460331 : Int) * (2199023255552 : Int) = (936966460331 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.hi) = N3.frac (936966460331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082P05AtanValue.lo = N3.frac (1705039210021) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G017082P05AtanValue.hi = N3.frac (1705039210023) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((936966460329 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262056795223 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1262056795223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (957009549258913766557 : Int) * (-1262056795223 : Int) * (1374637173097408642324029767680000 : Int) = (-1207800404735512462887043374757211 : Int) * 625112612896104402500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1207800404735512462887043374757211) (1374637173097408642324029767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (1705039210021 : Int) * (4295741165929402007262593024 : Int) = (204731157970263136353203125 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082P05AtanValue.lo) = N3.frac (204731157970263136353203125) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1207800404735512462887043374757211 : Int) * 4295741165929402007262593024 + (204731157970263136353203125 : Int) * 1374637173097408642324029767680000) * (1374637173097408642324029767680000 : Int) = (-1142286434185028259254018374757211 : Int) * 1374637173097408642324029767680000 * 4295741165929402007262593024 := rfl
  have hBridge57 : ((q11EdgeS000G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P05AtanValue.lo)) = N3.frac (-1142286434185028259254018374757211) (1374637173097408642324029767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((936966460331 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262056795221 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1262056795221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625112612896104402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (80861010182200508372001751040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (957009549258913766557 : Int) * (-1262056795221 : Int) * (80861010182200508372001751040000 : Int) = (-71047082631388143752266208660241 : Int) * 625112612896104402500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.hi) - (1 : Rat))) = N3.frac (-71047082631388143752266208660241) (80861010182200508372001751040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (252690656819376588662505472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (1705039210023 : Int) * (252690656819376588662505472 : Int) = (12043009292382546157734375 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082P05AtanValue.hi) = N3.frac (12043009292382546157734375) (252690656819376588662505472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (80861010182200508372001751040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (252690656819376588662505472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (80861010182200508372001751040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-71047082631388143752266208660241 : Int) * 252690656819376588662505472 + (12043009292382546157734375 : Int) * 80861010182200508372001751040000) * (80861010182200508372001751040000 : Int) = (-67193319657825728981791208660241 : Int) * 80861010182200508372001751040000 * 252690656819376588662505472 := rfl
  have hBridge77 : ((q11EdgeS000G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P05AtanValue.hi)) = N3.frac (-67193319657825728981791208660241) (80861010182200508372001751040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374637173097408642324029767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-913664522696 : Int) * 1374637173097408642324029767680000 ≤ (-1142286434185028259254018374757211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 999485802504563160327911861387264 rfl
  have hInt80 : (-1142286434185028259254018374757211 : Int) * 1099511627776 < ((-913664522696 : Int)+1) * 1374637173097408642324029767680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375151370592845481996117906292735 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P05AtanValue.lo))) = N3.frac (-913664522696) 1099511627776 := root129_rdn_cert (-913664522696 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (80861010182200508372001751040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-913664522693 : Int)-1) * 80861010182200508372001751040000 < (-67193319657825728981791208660241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25834846606059959105768059305983 rfl
  have hInt84 : (-67193319657825728981791208660241 : Int) * 1099511627776 ≤ (-913664522693 : Int) * 80861010182200508372001751040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55026163576140549266233691734016 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P05AtanValue.hi))) = N3.frac (-913664522693) 1099511627776 := root129_rup_cert (-913664522693 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082P05.g.lo = N3.frac (-114208065337) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-913664522696 : Int) * 137438953472 = (-114208065337 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P05AtanValue.lo))) = q11EdgeS000G017082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082P05.g.hi = N3.frac (-913664522693) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-913664522693 : Int) * 1099511627776 = (-913664522693 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P05AtanValue.hi))) = q11EdgeS000G017082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082P05.l.lo = N3.frac (936966460329) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936966460329 : Int) * 2199023255552 = (936966460329 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.lo) = q11EdgeS000G017082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082P05.l.hi = N3.frac (936966460331) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (936966460331 : Int) * 2199023255552 = (936966460331 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P05LogValue.hi) = q11EdgeS000G017082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082P05.a.lo = N3.frac (1705039210021) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1705039210021 : Int) * 1099511627776 = (1705039210021 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G017082P05AtanValue.lo = q11EdgeS000G017082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082P05.a.hi = N3.frac (1705039210023) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1705039210023 : Int) * 1099511627776 = (1705039210023 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G017082P05AtanValue.hi = q11EdgeS000G017082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082P05_exact : edge (q11EdgeS000G017082X - pinnedEdge 5) q11EdgeS000G017082Y = q11EdgeS000G017082P05 := by
  rw [q11EdgeS000G017082P05U_exact]
  exact q11EdgeS000G017082P05AtU_exact

end Li2Lean.P0.Q11Data
end
