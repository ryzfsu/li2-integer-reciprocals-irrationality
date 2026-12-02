/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G012.Coordinates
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
def q11EdgeS000G012082P08U : Rat := ((1445339110906848834431 : Rat) / 1250114904365912845000)
def q11EdgeS000G012082P08LogArgument : Rat := ((2089758357998604713425077601328863251093761 : Rat) / 1562787274117795418332975970135994025000000)
def q11EdgeS000G012082P08AtanArgument : Rat := ((1445339110906848834431 : Rat) / 27444716825000000000)
theorem q11EdgeS000G012082P08U_exact : q11EdgeS000G012082X - pinnedEdge 8 = q11EdgeS000G012082P08U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 32 - (40 : Int) * 1250114904365912845000) * (1250114904365912845000 : Int) = (1445339110906848834431 : Int) * 1250114904365912845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G012082X - pinnedEdge 8) = N3.frac (1445339110906848834431) (1250114904365912845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082P08U = N3.frac (1445339110906848834431) (1250114904365912845000) := rfl
  have hInt9 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1445339110906848834431 : Int) * 1250114904365912845000 = (1445339110906848834431 : Int) * 1250114904365912845000 := rfl
  have hBridge12 : (q11EdgeS000G012082X - pinnedEdge 8) = q11EdgeS000G012082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082P08LogArgument_exact : q11EdgeS000G012082P08U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082P08LogArgument := by
  have hBridge1 : q11EdgeS000G012082P08U = N3.frac (1445339110906848834431) (1250114904365912845000) := rfl
  have hInt2 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1445339110906848834431 : Int) * (1445339110906848834431 : Int) * (1562787274117795418332975970135994025000000 : Int) = (2089005145517000275344452601328863251093761 : Int) * 1250114904365912845000 * 1250114904365912845000 := rfl
  have hBridge6 : (q11EdgeS000G012082P08U * q11EdgeS000G012082P08U) = N3.frac (2089005145517000275344452601328863251093761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08U ^ 2) = (q11EdgeS000G012082P08U * q11EdgeS000G012082P08U) := pow_two q11EdgeS000G012082P08U
  have hBridge8 : (q11EdgeS000G012082P08U ^ 2) = N3.frac (2089005145517000275344452601328863251093761) (1562787274117795418332975970135994025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt10 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5488943365000000 : Int) * (5488943365000000 : Int) * (62511490964711816733319038805439761 : Int) = (30128499264177523225000000000000 : Int) * 250022980873182569 * 250022980873182569 := rfl
  have hBridge14 : (q11EdgeS000G012082Y * q11EdgeS000G012082Y) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G012082Y ^ 2) = (q11EdgeS000G012082Y * q11EdgeS000G012082Y) := pow_two q11EdgeS000G012082Y
  have hBridge16 : (q11EdgeS000G012082Y ^ 2) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := hBridge15.trans hBridge14
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2089005145517000275344452601328863251093761 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 1562787274117795418332975970135994025000000) * (1562787274117795418332975970135994025000000 : Int) = (2089758357998604713425077601328863251093761 : Int) * 1562787274117795418332975970135994025000000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082P08U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (2089758357998604713425077601328863251093761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082P08LogArgument = N3.frac (2089758357998604713425077601328863251093761) (1562787274117795418332975970135994025000000) := rfl
  have hInt23 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2089758357998604713425077601328863251093761 : Int) * 1562787274117795418332975970135994025000000 = (2089758357998604713425077601328863251093761 : Int) * 1562787274117795418332975970135994025000000 := rfl
  have hBridge26 : ((q11EdgeS000G012082P08U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082P08AtanArgument_exact : q11EdgeS000G012082P08U / q11EdgeS000G012082Y = q11EdgeS000G012082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G012082P08U = N3.frac (1445339110906848834431) (1250114904365912845000) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1445339110906848834431 : Int) * 250022980873182569 * (27444716825000000000 : Int) = (1445339110906848834431 : Int) * 1250114904365912845000 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082P08U / q11EdgeS000G012082Y) = N3.frac (1445339110906848834431) (27444716825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082P08AtanArgument = N3.frac (1445339110906848834431) (27444716825000000000) := rfl
  have hInt10 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1445339110906848834431 : Int) * 27444716825000000000 = (1445339110906848834431 : Int) * 27444716825000000000 := rfl
  have hBridge13 : (q11EdgeS000G012082P08U / q11EdgeS000G012082Y) = q11EdgeS000G012082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082P08LogK : Int := 1
def q11EdgeS000G012082P08LogDown : Rat := ((735133198201 : Rat) / 1099511627776)
def q11EdgeS000G012082P08LogUp : Rat := ((367566599101 : Rat) / 549755813888)
def q11EdgeS000G012082P08LogY : Rat := ((-364378429575 : Rat) / 1834644825977)
theorem q11EdgeS000G012082P08LogK_exact : logRed q11EdgeS000G012082P08LogArgument = q11EdgeS000G012082P08LogK := by
  have hBridge1 : q11EdgeS000G012082P08LogArgument = N3.frac (2089758357998604713425077601328863251093761) (1562787274117795418332975970135994025000000) := rfl
  have hInt2 : (1562787274117795418332975970135994025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (536916805756255022689849620435236072627841 : Int) * 2089758357998604713425077601328863251093761 + (-717964882976436572835872403251665450919870 : Int) * 1562787274117795418332975970135994025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082P08LogArgument.num = (2089758357998604713425077601328863251093761 : Int) ∧ q11EdgeS000G012082P08LogArgument.den = (1562787274117795418332975970135994025000000 : Nat) := N3.canonical hInt2 (536916805756255022689849620435236072627841) (-717964882976436572835872403251665450919870) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2089758357998604713425077601328863251093761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2089758357998604713425077601328863251093761 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2089758357998604713425077601328863251093761 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562787274117795418332975970135994025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562787274117795418332975970135994025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562787274117795418332975970135994025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2089758357998604713425077601328863251093761 : Int) * 1 * (1562787274117795418332975970135994025000000 : Int) = (2089758357998604713425077601328863251093761 : Int) * 1562787274117795418332975970135994025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082P08LogArgument / pow2z (0 : Int)) = N3.frac (2089758357998604713425077601328863251093761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt41 : (4 : Int) * 1562787274117795418332975970135994025000000 < (2089758357998604713425077601328863251093761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18125977524632466943328923442613653281282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G012082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G012082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2089758357998604713425077601328863251093761 : Int) - (Nat.log2 1562787274117795418332975970135994025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G012082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G012082P08LogDown_exact : rdn (q11EdgeS000G012082P08LogArgument / pow2z q11EdgeS000G012082P08LogK) = q11EdgeS000G012082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G012082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P08LogArgument = N3.frac (2089758357998604713425077601328863251093761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125574548235590836665951940271988050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2089758357998604713425077601328863251093761 : Int) * 1 * (3125574548235590836665951940271988050000000 : Int) = (2089758357998604713425077601328863251093761 : Int) * 1562787274117795418332975970135994025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P08LogArgument / pow2z q11EdgeS000G012082P08LogK) = N3.frac (2089758357998604713425077601328863251093761) (3125574548235590836665951940271988050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125574548235590836665951940271988050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735133198201 : Int) * 3125574548235590836665951940271988050000000 ≤ (2089758357998604713425077601328863251093761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1471184621702407919908108892855071457905536 rfl
  have hInt18 : (2089758357998604713425077601328863251093761 : Int) * 1099511627776 < ((735133198201 : Int)+1) * 3125574548235590836665951940271988050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1654389926533182916757843047416916592094463 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082P08LogArgument / pow2z q11EdgeS000G012082P08LogK)) = N3.frac (735133198201) 1099511627776 := root129_rdn_cert (735133198201 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P08LogDown = N3.frac (735133198201) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735133198201 : Int) * 1099511627776 = (735133198201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082P08LogArgument / pow2z q11EdgeS000G012082P08LogK)) = q11EdgeS000G012082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P08LogUp_exact : rup (q11EdgeS000G012082P08LogArgument / pow2z q11EdgeS000G012082P08LogK) = q11EdgeS000G012082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G012082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P08LogArgument = N3.frac (2089758357998604713425077601328863251093761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125574548235590836665951940271988050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2089758357998604713425077601328863251093761 : Int) * 1 * (3125574548235590836665951940271988050000000 : Int) = (2089758357998604713425077601328863251093761 : Int) * 1562787274117795418332975970135994025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P08LogArgument / pow2z q11EdgeS000G012082P08LogK) = N3.frac (2089758357998604713425077601328863251093761) (3125574548235590836665951940271988050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125574548235590836665951940271988050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735133198202 : Int)-1) * 3125574548235590836665951940271988050000000 < (2089758357998604713425077601328863251093761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1471184621702407919908108892855071457905535 rfl
  have hInt18 : (2089758357998604713425077601328863251093761 : Int) * 1099511627776 ≤ (735133198202 : Int) * 3125574548235590836665951940271988050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1654389926533182916757843047416916592094464 rfl
  have hBridge19 : (rup (q11EdgeS000G012082P08LogArgument / pow2z q11EdgeS000G012082P08LogK)) = N3.frac (735133198202) 1099511627776 := root129_rup_cert (735133198202 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P08LogUp = N3.frac (367566599101) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735133198202 : Int) * 549755813888 = (367566599101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082P08LogArgument / pow2z q11EdgeS000G012082P08LogK)) = q11EdgeS000G012082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P08LogY_exact : logCoordinate q11EdgeS000G012082P08LogDown = q11EdgeS000G012082P08LogY := by
  have hBridge1 : q11EdgeS000G012082P08LogDown = N3.frac (735133198201) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735133198201 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364378429575 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082P08LogDown - (1 : Rat)) = N3.frac (-364378429575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735133198201 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834644825977 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082P08LogDown + (1 : Rat)) = N3.frac (1834644825977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364378429575 : Int) * 1099511627776 * (1834644825977 : Int) = (-364378429575 : Int) * 1099511627776 * (1834644825977 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082P08LogDown - (1 : Rat)) / (q11EdgeS000G012082P08LogDown + (1 : Rat))) = N3.frac (-364378429575) (1834644825977) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082P08LogDown = ((q11EdgeS000G012082P08LogDown - (1 : Rat)) / (q11EdgeS000G012082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082P08LogDown = N3.frac (-364378429575) (1834644825977) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt23 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364378429575 : Int) * 1834644825977 = (-364378429575 : Int) * 1834644825977 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082P08LogDown = q11EdgeS000G012082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082P08LogH0 : Rat := ((33714842682200587208220697515674130022904240852508241826781349876895818336073943205284430802185733161077430089438286982960348 : Rat) / 33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973)
def q11EdgeS000G012082P08LogH1 : Rat := ((10124123213194108128665085744014670272236561980432624517225944368742509934138966896057138139957886637 : Rat) / 29650224322878386955780582556620042561316854222962292081542172529513552319804672539921814698203343911)
def q11EdgeS000G012082P08LogH2 : Rat := ((3021668202606963789401959712014375240881347003803979258353755363899378719328 : Rat) / 14681577844179076554497466800603478800097557298661456870358235296527749237265)
def q11EdgeS000G012082P08LogH3 : Rat := ((128570579997374869229381308021079892264069391297751 : Rat) / 872365992165680385576966050575736423418261703411757)
def q11EdgeS000G012082P08LogH4 : Rat := ((38220082771781831866175444 : Rat) / 333226242110933484786448371)
def q11EdgeS000G012082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P08LogP1 : Rat := ((132771639939543234680625 : Rat) / 3365921637484176614004529)
def q11EdgeS000G012082P08LogP2 : Rat := ((17628308372235712242557935422881983745750390625 : Rat) / 11329428469684160851648909747736836667769632511841)
def q11EdgeS000G012082P08LogP3 : Rat := ((2340539411941715478774666915071405810163330054188290326527140869140625 : Rat) / 38133968426439159881811602079489555324928720256263524338592818952020127889)
def q11EdgeS000G012082P08LogP4 : Rat := ((310757256066635706581789455681743359849507813870258888124731727627816327192863867340087890625 : Rat) / 128355949449689986821560963448571612819553481484685247106243171123435291427725855151176687005209281)
def q11EdgeS000G012082P08LogP5 : Rat := ((41259750511079793544109462255866406755141225135280104980142615893846354240098037296089986980430108685398101806640625 : Rat) / 432036067552536718576824290250138983760743656242929935861221880985162701525294728331271085503038007459012706251401126833649)
def q11EdgeS000G012082P08LogP6 : Rat := ((5478124738852471305928511849208630488757934160263042150346751252576151036866188237085493155768095012370887758162200738105833530426025390625 : Rat) / 1454199547948658735610131912161254070222178647155788728449443144269445826946984963854853889197845422859236014540570989407122367656126309787915596321)
theorem q11EdgeS000G012082P08LogH6_exact : hsum (q11EdgeS000G012082P08LogY ^ 2) 6 0 = q11EdgeS000G012082P08LogH6 := by
  have hBridge1 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt2 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge6 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge8 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082P08LogH5_exact : hsum (q11EdgeS000G012082P08LogY ^ 2) 5 1 = q11EdgeS000G012082P08LogH5 := by
  have hBridge1 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt2 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge6 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge8 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132771639939543234680625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365921637484176614004529 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH6)) = q11EdgeS000G012082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P08LogY ^ 2) 5 0 q11EdgeS000G012082P08LogH6 q11EdgeS000G012082P08LogH5 q11EdgeS000G012082P08LogH6_exact hBridge32
theorem q11EdgeS000G012082P08LogH4_exact : hsum (q11EdgeS000G012082P08LogY ^ 2) 4 2 = q11EdgeS000G012082P08LogH4 := by
  have hBridge1 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt2 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge6 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge8 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P08LogH4 = N3.frac (38220082771781831866175444) (333226242110933484786448371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37025138012325942754049819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132771639939543234680625 : Int) * (1 : Int) * (37025138012325942754049819 : Int) = (132771639939543234680625 : Int) * 3365921637484176614004529 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH5) = N3.frac (132771639939543234680625) (37025138012325942754049819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37025138012325942754049819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333226242110933484786448371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37025138012325942754049819 + (132771639939543234680625 : Int) * 9) * (333226242110933484786448371 : Int) = (38220082771781831866175444 : Int) * 9 * 37025138012325942754049819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH5)) = N3.frac (38220082771781831866175444) (333226242110933484786448371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333226242110933484786448371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333226242110933484786448371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38220082771781831866175444 : Int) * 333226242110933484786448371 = (38220082771781831866175444 : Int) * 333226242110933484786448371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH5)) = q11EdgeS000G012082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P08LogY ^ 2) 4 1 q11EdgeS000G012082P08LogH5 q11EdgeS000G012082P08LogH4 q11EdgeS000G012082P08LogH5_exact hBridge32
theorem q11EdgeS000G012082P08LogH3_exact : hsum (q11EdgeS000G012082P08LogY ^ 2) 3 3 = q11EdgeS000G012082P08LogH3 := by
  have hBridge1 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt2 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge6 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge8 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P08LogH3 = N3.frac (128570579997374869229381308021079892264069391297751) (872365992165680385576966050575736423418261703411757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P08LogH4 = N3.frac (38220082771781831866175444) (333226242110933484786448371) := rfl
  have hInt19 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333226242110933484786448371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124623713166525769368138007225105203345465957630251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132771639939543234680625 : Int) * (38220082771781831866175444 : Int) * (124623713166525769368138007225105203345465957630251 : Int) = (563838118692728551606185827996384131229061952500 : Int) * 3365921637484176614004529 * 333226242110933484786448371 := rfl
  have hBridge23 : ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH4) = N3.frac (563838118692728551606185827996384131229061952500) (124623713166525769368138007225105203345465957630251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124623713166525769368138007225105203345465957630251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (872365992165680385576966050575736423418261703411757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124623713166525769368138007225105203345465957630251 + (563838118692728551606185827996384131229061952500 : Int) * 7) * (872365992165680385576966050575736423418261703411757 : Int) = (128570579997374869229381308021079892264069391297751 : Int) * 7 * 124623713166525769368138007225105203345465957630251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH4)) = N3.frac (128570579997374869229381308021079892264069391297751) (872365992165680385576966050575736423418261703411757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (872365992165680385576966050575736423418261703411757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (872365992165680385576966050575736423418261703411757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128570579997374869229381308021079892264069391297751 : Int) * 872365992165680385576966050575736423418261703411757 = (128570579997374869229381308021079892264069391297751 : Int) * 872365992165680385576966050575736423418261703411757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH4)) = q11EdgeS000G012082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P08LogY ^ 2) 3 2 q11EdgeS000G012082P08LogH4 q11EdgeS000G012082P08LogH3 q11EdgeS000G012082P08LogH4_exact hBridge32
theorem q11EdgeS000G012082P08LogH2_exact : hsum (q11EdgeS000G012082P08LogY ^ 2) 2 4 = q11EdgeS000G012082P08LogH2 := by
  have hBridge1 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt2 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge6 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge8 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P08LogH2 = N3.frac (3021668202606963789401959712014375240881347003803979258353755363899378719328) (14681577844179076554497466800603478800097557298661456870358235296527749237265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P08LogH3 = N3.frac (128570579997374869229381308021079892264069391297751) (872365992165680385576966050575736423418261703411757) := rfl
  have hInt19 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (872365992165680385576966050575736423418261703411757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2936315568835815310899493360120695760019511459732291374071647059305549847453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132771639939543234680625 : Int) * (128570579997374869229381308021079892264069391297751 : Int) * (2936315568835815310899493360120695760019511459732291374071647059305549847453 : Int) = (17070526754229695700493270378735896172367108814337576856421660918765774375 : Int) * 3365921637484176614004529 * 872365992165680385576966050575736423418261703411757 := rfl
  have hBridge23 : ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH3) = N3.frac (17070526754229695700493270378735896172367108814337576856421660918765774375) (2936315568835815310899493360120695760019511459732291374071647059305549847453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2936315568835815310899493360120695760019511459732291374071647059305549847453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14681577844179076554497466800603478800097557298661456870358235296527749237265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2936315568835815310899493360120695760019511459732291374071647059305549847453 + (17070526754229695700493270378735896172367108814337576856421660918765774375 : Int) * 5) * (14681577844179076554497466800603478800097557298661456870358235296527749237265 : Int) = (3021668202606963789401959712014375240881347003803979258353755363899378719328 : Int) * 5 * 2936315568835815310899493360120695760019511459732291374071647059305549847453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH3)) = N3.frac (3021668202606963789401959712014375240881347003803979258353755363899378719328) (14681577844179076554497466800603478800097557298661456870358235296527749237265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14681577844179076554497466800603478800097557298661456870358235296527749237265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14681577844179076554497466800603478800097557298661456870358235296527749237265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3021668202606963789401959712014375240881347003803979258353755363899378719328 : Int) * 14681577844179076554497466800603478800097557298661456870358235296527749237265 = (3021668202606963789401959712014375240881347003803979258353755363899378719328 : Int) * 14681577844179076554497466800603478800097557298661456870358235296527749237265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH3)) = q11EdgeS000G012082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P08LogY ^ 2) 2 3 q11EdgeS000G012082P08LogH3 q11EdgeS000G012082P08LogH2 q11EdgeS000G012082P08LogH3_exact hBridge32
theorem q11EdgeS000G012082P08LogH1_exact : hsum (q11EdgeS000G012082P08LogY ^ 2) 1 5 = q11EdgeS000G012082P08LogH1 := by
  have hBridge1 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt2 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge6 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge8 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P08LogH1 = N3.frac (10124123213194108128665085744014670272236561980432624517225944368742509934138966896057138139957886637) (29650224322878386955780582556620042561316854222962292081542172529513552319804672539921814698203343911) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P08LogH2 = N3.frac (3021668202606963789401959712014375240881347003803979258353755363899378719328) (14681577844179076554497466800603478800097557298661456870358235296527749237265) := rfl
  have hInt19 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14681577844179076554497466800603478800097557298661456870358235296527749237265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9883408107626128985260194185540014187105618074320764027180724176504517439934890846640604899401114637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132771639939543234680625 : Int) * (3021668202606963789401959712014375240881347003803979258353755363899378719328 : Int) * (9883408107626128985260194185540014187105618074320764027180724176504517439934890846640604899401114637 : Int) = (80238368522659714468297186158218695043647968703953496681740064079330831401358683138844413518924000 : Int) * 3365921637484176614004529 * 14681577844179076554497466800603478800097557298661456870358235296527749237265 := rfl
  have hBridge23 : ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH2) = N3.frac (80238368522659714468297186158218695043647968703953496681740064079330831401358683138844413518924000) (9883408107626128985260194185540014187105618074320764027180724176504517439934890846640604899401114637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9883408107626128985260194185540014187105618074320764027180724176504517439934890846640604899401114637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29650224322878386955780582556620042561316854222962292081542172529513552319804672539921814698203343911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9883408107626128985260194185540014187105618074320764027180724176504517439934890846640604899401114637 + (80238368522659714468297186158218695043647968703953496681740064079330831401358683138844413518924000 : Int) * 3) * (29650224322878386955780582556620042561316854222962292081542172529513552319804672539921814698203343911 : Int) = (10124123213194108128665085744014670272236561980432624517225944368742509934138966896057138139957886637 : Int) * 3 * 9883408107626128985260194185540014187105618074320764027180724176504517439934890846640604899401114637 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH2)) = N3.frac (10124123213194108128665085744014670272236561980432624517225944368742509934138966896057138139957886637) (29650224322878386955780582556620042561316854222962292081542172529513552319804672539921814698203343911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29650224322878386955780582556620042561316854222962292081542172529513552319804672539921814698203343911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29650224322878386955780582556620042561316854222962292081542172529513552319804672539921814698203343911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10124123213194108128665085744014670272236561980432624517225944368742509934138966896057138139957886637 : Int) * 29650224322878386955780582556620042561316854222962292081542172529513552319804672539921814698203343911 = (10124123213194108128665085744014670272236561980432624517225944368742509934138966896057138139957886637 : Int) * 29650224322878386955780582556620042561316854222962292081542172529513552319804672539921814698203343911 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH2)) = q11EdgeS000G012082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P08LogY ^ 2) 1 4 q11EdgeS000G012082P08LogH2 q11EdgeS000G012082P08LogH1 q11EdgeS000G012082P08LogH2_exact hBridge32
theorem q11EdgeS000G012082P08LogH0_exact : hsum (q11EdgeS000G012082P08LogY ^ 2) 0 6 = q11EdgeS000G012082P08LogH0 := by
  have hBridge1 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt2 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge6 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge8 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P08LogH0 = N3.frac (33714842682200587208220697515674130022904240852508241826781349876895818336073943205284430802185733161077430089438286982960348) (33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P08LogH1 = N3.frac (10124123213194108128665085744014670272236561980432624517225944368742509934138966896057138139957886637) (29650224322878386955780582556620042561316854222962292081542172529513552319804672539921814698203343911) := rfl
  have hInt19 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29650224322878386955780582556620042561316854222962292081542172529513552319804672539921814698203343911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132771639939543234680625 : Int) * (10124123213194108128665085744014670272236561980432624517225944368742509934138966896057138139957886637 : Int) * (33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973 : Int) = (448065480655259877805227166413428273326979321802636765467265041038290318626249123776557218451806586733451708080400216769375 : Int) * 3365921637484176614004529 * 29650224322878386955780582556620042561316854222962292081542172529513552319804672539921814698203343911 := rfl
  have hBridge23 : ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH1) = N3.frac (448065480655259877805227166413428273326979321802636765467265041038290318626249123776557218451806586733451708080400216769375) (33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973 + (448065480655259877805227166413428273326979321802636765467265041038290318626249123776557218451806586733451708080400216769375 : Int) * 1) * (33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973 : Int) = (33714842682200587208220697515674130022904240852508241826781349876895818336073943205284430802185733161077430089438286982960348 : Int) * 1 * 33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH1)) = N3.frac (33714842682200587208220697515674130022904240852508241826781349876895818336073943205284430802185733161077430089438286982960348) (33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33714842682200587208220697515674130022904240852508241826781349876895818336073943205284430802185733161077430089438286982960348 : Int) * 33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973 = (33714842682200587208220697515674130022904240852508241826781349876895818336073943205284430802185733161077430089438286982960348 : Int) * 33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P08LogY ^ 2) * q11EdgeS000G012082P08LogH1)) = q11EdgeS000G012082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P08LogY ^ 2) 0 5 q11EdgeS000G012082P08LogH1 q11EdgeS000G012082P08LogH0 q11EdgeS000G012082P08LogH1_exact hBridge32
theorem q11EdgeS000G012082P08LogP0_exact : (q11EdgeS000G012082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P08LogP0 := by
  have hBridge1 : q11EdgeS000G012082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082P08LogP1_exact : (q11EdgeS000G012082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P08LogP1 := by
  have hBridge1 : q11EdgeS000G012082P08LogP1 = N3.frac (132771639939543234680625) (3365921637484176614004529) := rfl
  have hBridge2 : q11EdgeS000G012082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt4 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge8 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge10 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132771639939543234680625 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1 * 3365921637484176614004529 := rfl
  have hBridge15 : (q11EdgeS000G012082P08LogP0 * (q11EdgeS000G012082P08LogY ^ 2)) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132771639939543234680625 : Int) * 3365921637484176614004529 = (132771639939543234680625 : Int) * 3365921637484176614004529 := rfl
  have hBridge19 : (q11EdgeS000G012082P08LogP0 * (q11EdgeS000G012082P08LogY ^ 2)) = q11EdgeS000G012082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P08LogY ^ 2) 0 q11EdgeS000G012082P08LogP0 q11EdgeS000G012082P08LogP1 q11EdgeS000G012082P08LogP0_exact hBridge19
theorem q11EdgeS000G012082P08LogP2_exact : (q11EdgeS000G012082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P08LogP2 := by
  have hBridge1 : q11EdgeS000G012082P08LogP2 = N3.frac (17628308372235712242557935422881983745750390625) (11329428469684160851648909747736836667769632511841) := rfl
  have hBridge2 : q11EdgeS000G012082P08LogP1 = N3.frac (132771639939543234680625) (3365921637484176614004529) := rfl
  have hBridge3 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt4 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge8 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge10 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge9.trans hBridge8
  have hInt11 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11329428469684160851648909747736836667769632511841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132771639939543234680625 : Int) * (132771639939543234680625 : Int) * (11329428469684160851648909747736836667769632511841 : Int) = (17628308372235712242557935422881983745750390625 : Int) * 3365921637484176614004529 * 3365921637484176614004529 := rfl
  have hBridge15 : (q11EdgeS000G012082P08LogP1 * (q11EdgeS000G012082P08LogY ^ 2)) = N3.frac (17628308372235712242557935422881983745750390625) (11329428469684160851648909747736836667769632511841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11329428469684160851648909747736836667769632511841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11329428469684160851648909747736836667769632511841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17628308372235712242557935422881983745750390625 : Int) * 11329428469684160851648909747736836667769632511841 = (17628308372235712242557935422881983745750390625 : Int) * 11329428469684160851648909747736836667769632511841 := rfl
  have hBridge19 : (q11EdgeS000G012082P08LogP1 * (q11EdgeS000G012082P08LogY ^ 2)) = q11EdgeS000G012082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P08LogY ^ 2) 1 q11EdgeS000G012082P08LogP1 q11EdgeS000G012082P08LogP2 q11EdgeS000G012082P08LogP1_exact hBridge19
theorem q11EdgeS000G012082P08LogP3_exact : (q11EdgeS000G012082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P08LogP3 := by
  have hBridge1 : q11EdgeS000G012082P08LogP3 = N3.frac (2340539411941715478774666915071405810163330054188290326527140869140625) (38133968426439159881811602079489555324928720256263524338592818952020127889) := rfl
  have hBridge2 : q11EdgeS000G012082P08LogP2 = N3.frac (17628308372235712242557935422881983745750390625) (11329428469684160851648909747736836667769632511841) := rfl
  have hBridge3 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt4 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge8 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge10 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge9.trans hBridge8
  have hInt11 : (11329428469684160851648909747736836667769632511841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38133968426439159881811602079489555324928720256263524338592818952020127889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17628308372235712242557935422881983745750390625 : Int) * (132771639939543234680625 : Int) * (38133968426439159881811602079489555324928720256263524338592818952020127889 : Int) = (2340539411941715478774666915071405810163330054188290326527140869140625 : Int) * 11329428469684160851648909747736836667769632511841 * 3365921637484176614004529 := rfl
  have hBridge15 : (q11EdgeS000G012082P08LogP2 * (q11EdgeS000G012082P08LogY ^ 2)) = N3.frac (2340539411941715478774666915071405810163330054188290326527140869140625) (38133968426439159881811602079489555324928720256263524338592818952020127889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38133968426439159881811602079489555324928720256263524338592818952020127889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38133968426439159881811602079489555324928720256263524338592818952020127889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2340539411941715478774666915071405810163330054188290326527140869140625 : Int) * 38133968426439159881811602079489555324928720256263524338592818952020127889 = (2340539411941715478774666915071405810163330054188290326527140869140625 : Int) * 38133968426439159881811602079489555324928720256263524338592818952020127889 := rfl
  have hBridge19 : (q11EdgeS000G012082P08LogP2 * (q11EdgeS000G012082P08LogY ^ 2)) = q11EdgeS000G012082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P08LogY ^ 2) 2 q11EdgeS000G012082P08LogP2 q11EdgeS000G012082P08LogP3 q11EdgeS000G012082P08LogP2_exact hBridge19
theorem q11EdgeS000G012082P08LogP4_exact : (q11EdgeS000G012082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P08LogP4 := by
  have hBridge1 : q11EdgeS000G012082P08LogP4 = N3.frac (310757256066635706581789455681743359849507813870258888124731727627816327192863867340087890625) (128355949449689986821560963448571612819553481484685247106243171123435291427725855151176687005209281) := rfl
  have hBridge2 : q11EdgeS000G012082P08LogP3 = N3.frac (2340539411941715478774666915071405810163330054188290326527140869140625) (38133968426439159881811602079489555324928720256263524338592818952020127889) := rfl
  have hBridge3 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt4 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge8 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge10 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge9.trans hBridge8
  have hInt11 : (38133968426439159881811602079489555324928720256263524338592818952020127889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128355949449689986821560963448571612819553481484685247106243171123435291427725855151176687005209281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2340539411941715478774666915071405810163330054188290326527140869140625 : Int) * (132771639939543234680625 : Int) * (128355949449689986821560963448571612819553481484685247106243171123435291427725855151176687005209281 : Int) = (310757256066635706581789455681743359849507813870258888124731727627816327192863867340087890625 : Int) * 38133968426439159881811602079489555324928720256263524338592818952020127889 * 3365921637484176614004529 := rfl
  have hBridge15 : (q11EdgeS000G012082P08LogP3 * (q11EdgeS000G012082P08LogY ^ 2)) = N3.frac (310757256066635706581789455681743359849507813870258888124731727627816327192863867340087890625) (128355949449689986821560963448571612819553481484685247106243171123435291427725855151176687005209281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128355949449689986821560963448571612819553481484685247106243171123435291427725855151176687005209281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128355949449689986821560963448571612819553481484685247106243171123435291427725855151176687005209281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310757256066635706581789455681743359849507813870258888124731727627816327192863867340087890625 : Int) * 128355949449689986821560963448571612819553481484685247106243171123435291427725855151176687005209281 = (310757256066635706581789455681743359849507813870258888124731727627816327192863867340087890625 : Int) * 128355949449689986821560963448571612819553481484685247106243171123435291427725855151176687005209281 := rfl
  have hBridge19 : (q11EdgeS000G012082P08LogP3 * (q11EdgeS000G012082P08LogY ^ 2)) = q11EdgeS000G012082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P08LogY ^ 2) 3 q11EdgeS000G012082P08LogP3 q11EdgeS000G012082P08LogP4 q11EdgeS000G012082P08LogP3_exact hBridge19
theorem q11EdgeS000G012082P08LogP5_exact : (q11EdgeS000G012082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P08LogP5 := by
  have hBridge1 : q11EdgeS000G012082P08LogP5 = N3.frac (41259750511079793544109462255866406755141225135280104980142615893846354240098037296089986980430108685398101806640625) (432036067552536718576824290250138983760743656242929935861221880985162701525294728331271085503038007459012706251401126833649) := rfl
  have hBridge2 : q11EdgeS000G012082P08LogP4 = N3.frac (310757256066635706581789455681743359849507813870258888124731727627816327192863867340087890625) (128355949449689986821560963448571612819553481484685247106243171123435291427725855151176687005209281) := rfl
  have hBridge3 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt4 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge8 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge10 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge9.trans hBridge8
  have hInt11 : (128355949449689986821560963448571612819553481484685247106243171123435291427725855151176687005209281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432036067552536718576824290250138983760743656242929935861221880985162701525294728331271085503038007459012706251401126833649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310757256066635706581789455681743359849507813870258888124731727627816327192863867340087890625 : Int) * (132771639939543234680625 : Int) * (432036067552536718576824290250138983760743656242929935861221880985162701525294728331271085503038007459012706251401126833649 : Int) = (41259750511079793544109462255866406755141225135280104980142615893846354240098037296089986980430108685398101806640625 : Int) * 128355949449689986821560963448571612819553481484685247106243171123435291427725855151176687005209281 * 3365921637484176614004529 := rfl
  have hBridge15 : (q11EdgeS000G012082P08LogP4 * (q11EdgeS000G012082P08LogY ^ 2)) = N3.frac (41259750511079793544109462255866406755141225135280104980142615893846354240098037296089986980430108685398101806640625) (432036067552536718576824290250138983760743656242929935861221880985162701525294728331271085503038007459012706251401126833649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432036067552536718576824290250138983760743656242929935861221880985162701525294728331271085503038007459012706251401126833649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432036067552536718576824290250138983760743656242929935861221880985162701525294728331271085503038007459012706251401126833649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41259750511079793544109462255866406755141225135280104980142615893846354240098037296089986980430108685398101806640625 : Int) * 432036067552536718576824290250138983760743656242929935861221880985162701525294728331271085503038007459012706251401126833649 = (41259750511079793544109462255866406755141225135280104980142615893846354240098037296089986980430108685398101806640625 : Int) * 432036067552536718576824290250138983760743656242929935861221880985162701525294728331271085503038007459012706251401126833649 := rfl
  have hBridge19 : (q11EdgeS000G012082P08LogP4 * (q11EdgeS000G012082P08LogY ^ 2)) = q11EdgeS000G012082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P08LogY ^ 2) 4 q11EdgeS000G012082P08LogP4 q11EdgeS000G012082P08LogP5 q11EdgeS000G012082P08LogP4_exact hBridge19
theorem q11EdgeS000G012082P08LogP6_exact : (q11EdgeS000G012082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P08LogP6 := by
  have hBridge1 : q11EdgeS000G012082P08LogP6 = N3.frac (5478124738852471305928511849208630488757934160263042150346751252576151036866188237085493155768095012370887758162200738105833530426025390625) (1454199547948658735610131912161254070222178647155788728449443144269445826946984963854853889197845422859236014540570989407122367656126309787915596321) := rfl
  have hBridge2 : q11EdgeS000G012082P08LogP5 = N3.frac (41259750511079793544109462255866406755141225135280104980142615893846354240098037296089986980430108685398101806640625) (432036067552536718576824290250138983760743656242929935861221880985162701525294728331271085503038007459012706251401126833649) := rfl
  have hBridge3 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hInt4 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge8 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge10 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge9.trans hBridge8
  have hInt11 : (432036067552536718576824290250138983760743656242929935861221880985162701525294728331271085503038007459012706251401126833649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1454199547948658735610131912161254070222178647155788728449443144269445826946984963854853889197845422859236014540570989407122367656126309787915596321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41259750511079793544109462255866406755141225135280104980142615893846354240098037296089986980430108685398101806640625 : Int) * (132771639939543234680625 : Int) * (1454199547948658735610131912161254070222178647155788728449443144269445826946984963854853889197845422859236014540570989407122367656126309787915596321 : Int) = (5478124738852471305928511849208630488757934160263042150346751252576151036866188237085493155768095012370887758162200738105833530426025390625 : Int) * 432036067552536718576824290250138983760743656242929935861221880985162701525294728331271085503038007459012706251401126833649 * 3365921637484176614004529 := rfl
  have hBridge15 : (q11EdgeS000G012082P08LogP5 * (q11EdgeS000G012082P08LogY ^ 2)) = N3.frac (5478124738852471305928511849208630488757934160263042150346751252576151036866188237085493155768095012370887758162200738105833530426025390625) (1454199547948658735610131912161254070222178647155788728449443144269445826946984963854853889197845422859236014540570989407122367656126309787915596321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1454199547948658735610131912161254070222178647155788728449443144269445826946984963854853889197845422859236014540570989407122367656126309787915596321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1454199547948658735610131912161254070222178647155788728449443144269445826946984963854853889197845422859236014540570989407122367656126309787915596321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5478124738852471305928511849208630488757934160263042150346751252576151036866188237085493155768095012370887758162200738105833530426025390625 : Int) * 1454199547948658735610131912161254070222178647155788728449443144269445826946984963854853889197845422859236014540570989407122367656126309787915596321 = (5478124738852471305928511849208630488757934160263042150346751252576151036866188237085493155768095012370887758162200738105833530426025390625 : Int) * 1454199547948658735610131912161254070222178647155788728449443144269445826946984963854853889197845422859236014540570989407122367656126309787915596321 := rfl
  have hBridge19 : (q11EdgeS000G012082P08LogP5 * (q11EdgeS000G012082P08LogY ^ 2)) = q11EdgeS000G012082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P08LogY ^ 2) 5 q11EdgeS000G012082P08LogP5 q11EdgeS000G012082P08LogP6 q11EdgeS000G012082P08LogP5_exact hBridge19
def q11EdgeS000G012082P08LogPositive : QI := ⟨((319493338377 : Rat) / 1099511627776), ((319493341805 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P08LogPositive_exact : logPos q11EdgeS000G012082P08LogArgument q11EdgeS000G012082P08LogK = q11EdgeS000G012082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082P08LogArgument q11EdgeS000G012082P08LogK q11EdgeS000G012082P08LogDown q11EdgeS000G012082P08LogUp q11EdgeS000G012082P08LogY q11EdgeS000G012082P08LogH0 q11EdgeS000G012082P08LogP6 q11EdgeS000G012082P08LogPositive
    q11EdgeS000G012082P08LogDown_exact q11EdgeS000G012082P08LogUp_exact q11EdgeS000G012082P08LogY_exact q11EdgeS000G012082P08LogH0_exact q11EdgeS000G012082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P08LogDown = N3.frac (735133198201) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082P08LogUp = N3.frac (367566599101) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G012082P08LogY = N3.frac (-364378429575) (1834644825977) := rfl
  have hBridge7 : q11EdgeS000G012082P08LogH0 = N3.frac (33714842682200587208220697515674130022904240852508241826781349876895818336073943205284430802185733161077430089438286982960348) (33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973) := rfl
  have hBridge8 : q11EdgeS000G012082P08LogP6 = N3.frac (5478124738852471305928511849208630488757934160263042150346751252576151036866188237085493155768095012370887758162200738105833530426025390625) (1454199547948658735610131912161254070222178647155788728449443144269445826946984963854853889197845422859236014540570989407122367656126309787915596321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735133198201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735133198200 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834644825977 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834644825976 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364378429575 : Int) * 1 < (0 : Int) * 1834644825977 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364378429574 rfl
  have hBridge16 : q11EdgeS000G012082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G012082P08LogY) = N3.frac (364378429575) (1834644825977) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364378429575) (1834644825977))
  have hInt18 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364378429575 : Int) * (33714842682200587208220697515674130022904240852508241826781349876895818336073943205284430802185733161077430089438286982960348 : Int) * (61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621 : Int) = (-12284961429908430772074291290772443445200206062444512356586917445041917861183112996219282736898194926703394490966374804729256388735492100 : Int) * 1834644825977 * 33266777201545327330415470349260701749577261530705605061314084835857528017447694081507873583733926574343978381357886766190973 := rfl
  have hBridge22 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogH0) = N3.frac (-12284961429908430772074291290772443445200206062444512356586917445041917861183112996219282736898194926703394490966374804729256388735492100) (61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12284961429908430772074291290772443445200206062444512356586917445041917861183112996219282736898194926703394490966374804729256388735492100 : Int) * (61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621 : Int) = (-24569922859816861544148582581544886890400412124889024713173834890083835722366225992438565473796389853406788981932749609458512777470984200 : Int) * 1 * 61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogH0)) = N3.frac (-24569922859816861544148582581544886890400412124889024713173834890083835722366225992438565473796389853406788981932749609458512777470984200) (61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1454199547948658735610131912161254070222178647155788728449443144269445826946984963854853889197845422859236014540570989407122367656126309787915596321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2667939676582099073324011314905098223624851881836937297714306726460773143977380086216324048634142755944929035663956904467044726612818066998781600989905226430617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364378429575 : Int) * (5478124738852471305928511849208630488757934160263042150346751252576151036866188237085493155768095012370887758162200738105833530426025390625 : Int) * (2667939676582099073324011314905098223624851881836937297714306726460773143977380086216324048634142755944929035663956904467044726612818066998781600989905226430617 : Int) = (1996110489359020482061980534831419984030080741637893667655380263116862087911309599245549771113189313497094278767735093076909481963013112545013427734375 : Int) * 1834644825977 * 1454199547948658735610131912161254070222178647155788728449443144269445826946984963854853889197845422859236014540570989407122367656126309787915596321 := rfl
  have hBridge32 : ((-q11EdgeS000G012082P08LogY) * q11EdgeS000G012082P08LogP6) = N3.frac (1996110489359020482061980534831419984030080741637893667655380263116862087911309599245549771113189313497094278767735093076909481963013112545013427734375) (2667939676582099073324011314905098223624851881836937297714306726460773143977380086216324048634142755944929035663956904467044726612818066998781600989905226430617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834644825977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364378429575 : Int) * (-364378429575 : Int) * (3365921637484176614004529 : Int) = (132771639939543234680625 : Int) * 1834644825977 * 1834644825977 := rfl
  have hBridge37 : (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) = N3.frac (132771639939543234680625) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G012082P08LogY ^ 2) = (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogY) := pow_two q11EdgeS000G012082P08LogY
  have hBridge39 : (q11EdgeS000G012082P08LogY ^ 2) = N3.frac (132771639939543234680625) (3365921637484176614004529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365921637484176614004529 - (132771639939543234680625 : Int) * 1) * (3365921637484176614004529 : Int) = (3233149997544633379323904 : Int) * 1 * 3365921637484176614004529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G012082P08LogY ^ 2)) = N3.frac (3233149997544633379323904) (3365921637484176614004529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2667939676582099073324011314905098223624851881836937297714306726460773143977380086216324048634142755944929035663956904467044726612818066998781600989905226430617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365921637484176614004529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2562700528357500774024321086139371574850782258508959844616817129969383174335534286920949518297953250381451392102397539806869490926479216707904829307631532244992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3233149997544633379323904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1996110489359020482061980534831419984030080741637893667655380263116862087911309599245549771113189313497094278767735093076909481963013112545013427734375 : Int) * 3365921637484176614004529 * (2562700528357500774024321086139371574850782258508959844616817129969383174335534286920949518297953250381451392102397539806869490926479216707904829307631532244992 : Int) = (1996110489359020482061980534831419984030080741637893667655380263116862087911309599245549771113189313497094278767735093076909481963013112545013427734375 : Int) * 2667939676582099073324011314905098223624851881836937297714306726460773143977380086216324048634142755944929035663956904467044726612818066998781600989905226430617 * (3233149997544633379323904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G012082P08LogY) * q11EdgeS000G012082P08LogP6) / ((1 : Rat) - (q11EdgeS000G012082P08LogY ^ 2))) = N3.frac (1996110489359020482061980534831419984030080741637893667655380263116862087911309599245549771113189313497094278767735093076909481963013112545013427734375) (2562700528357500774024321086139371574850782258508959844616817129969383174335534286920949518297953250381451392102397539806869490926479216707904829307631532244992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2562700528357500774024321086139371574850782258508959844616817129969383174335534286920949518297953250381451392102397539806869490926479216707904829307631532244992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1281350264178750387012160543069685787425391129254479922308408564984691587167767143460474759148976625190725696051198769903434745463239608353952414653815766122496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1996110489359020482061980534831419984030080741637893667655380263116862087911309599245549771113189313497094278767735093076909481963013112545013427734375 : Int) * (1281350264178750387012160543069685787425391129254479922308408564984691587167767143460474759148976625190725696051198769903434745463239608353952414653815766122496 : Int) = (1996110489359020482061980534831419984030080741637893667655380263116862087911309599245549771113189313497094278767735093076909481963013112545013427734375 : Int) * 1 * 2562700528357500774024321086139371574850782258508959844616817129969383174335534286920949518297953250381451392102397539806869490926479216707904829307631532244992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G012082P08LogY) * q11EdgeS000G012082P08LogP6) / ((1 : Rat) - (q11EdgeS000G012082P08LogY ^ 2)))) = N3.frac (1996110489359020482061980534831419984030080741637893667655380263116862087911309599245549771113189313497094278767735093076909481963013112545013427734375) (1281350264178750387012160543069685787425391129254479922308408564984691587167767143460474759148976625190725696051198769903434745463239608353952414653815766122496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G012082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G012082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G012082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G012082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367566599101 : Int) * 1099511627776 - (735133198201 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G012082P08LogUp - q11EdgeS000G012082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735133198201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735133198201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735133198201 : Int) = (1 : Int) * 1099511627776 * (735133198201 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G012082P08LogUp - q11EdgeS000G012082P08LogDown) / q11EdgeS000G012082P08LogDown) = N3.frac (1) (735133198201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1281350264178750387012160543069685787425391129254479922308408564984691587167767143460474759148976625190725696051198769903434745463239608353952414653815766122496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24569922859816861544148582581544886890400412124889024713173834890083835722366225992438565473796389853406788981932749609458512777470984200 : Int) * 1281350264178750387012160543069685787425391129254479922308408564984691587167767143460474759148976625190725696051198769903434745463239608353952414653815766122496 - (1996110489359020482061980534831419984030080741637893667655380263116862087911309599245549771113189313497094278767735093076909481963013112545013427734375 : Int) * 61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621) * (98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192 : Int) = (-39719123170644866400086128148286013300072673305400221125442834786366017743391964398843343265830260306172714695177410694050811020456549979965907026953820668705275 : Int) * 61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621 * 1281350264178750387012160543069685787425391129254479922308408564984691587167767143460474759148976625190725696051198769903434745463239608353952414653815766122496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P08LogY) * q11EdgeS000G012082P08LogP6) / ((1 : Rat) - (q11EdgeS000G012082P08LogY ^ 2))))) = N3.frac (-39719123170644866400086128148286013300072673305400221125442834786366017743391964398843343265830260306172714695177410694050811020456549979965907026953820668705275) (98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G012082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (47046647234804048442810231121237662139775808788583256729959230186377168756445918105343130328403091497271479890795853272707212162337040826441925014659792896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-39719123170644866400086128148286013300072673305400221125442834786366017743391964398843343265830260306172714695177410694050811020456549979965907026953820668705275 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192) * (47046647234804048442810231121237662139775808788583256729959230186377168756445918105343130328403091497271479890795853272707212162337040826441925014659792896000000000000000000000 : Int) = (13670697066592579458098104544537755582895622076889402893534798798280892835903490356713937387616084351641351115586328776764044725333541910418232958779615093004145580200649517257 : Int) * 98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P08LogY) * q11EdgeS000G012082P08LogP6) / ((1 : Rat) - (q11EdgeS000G012082P08LogY ^ 2))))) + ((q11EdgeS000G012082P08LogK : Rat) * L2.lo)) = N3.frac (13670697066592579458098104544537755582895622076889402893534798798280892835903490356713937387616084351641351115586328776764044725333541910418232958779615093004145580200649517257) (47046647234804048442810231121237662139775808788583256729959230186377168756445918105343130328403091497271479890795853272707212162337040826441925014659792896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1281350264178750387012160543069685787425391129254479922308408564984691587167767143460474759148976625190725696051198769903434745463239608353952414653815766122496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24569922859816861544148582581544886890400412124889024713173834890083835722366225992438565473796389853406788981932749609458512777470984200 : Int) * 1281350264178750387012160543069685787425391129254479922308408564984691587167767143460474759148976625190725696051198769903434745463239608353952414653815766122496 + (1996110489359020482061980534831419984030080741637893667655380263116862087911309599245549771113189313497094278767735093076909481963013112545013427734375 : Int) * 61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621) * (98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192 : Int) = (-39719122863243851038796973910741010936033995764767786913207209967437457223395202860501664982015595554741560416624891763819606686612489757661887695021752797611525 : Int) * 61032720669744758115587592578028003571958074414317601439733069588620849099135726527867945584784845057858203970404190307114908946733305621 * 1281350264178750387012160543069685787425391129254479922308408564984691587167767143460474759148976625190725696051198769903434745463239608353952414653815766122496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P08LogY) * q11EdgeS000G012082P08LogP6) / ((1 : Rat) - (q11EdgeS000G012082P08LogY ^ 2))))) = N3.frac (-39719122863243851038796973910741010936033995764767786913207209967437457223395202860501664982015595554741560416624891763819606686612489757661887695021752797611525) (98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735133198201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39719122863243851038796973910741010936033995764767786913207209967437457223395202860501664982015595554741560416624891763819606686612489757661887695021752797611525 : Int) * 735133198201 + (1 : Int) * 98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192) * (98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192 : Int) = (-39719122863109638666694595950920784735485642431768756583713384199838959406382559675541901010276770615788160862208288518324216811786035367881286169939554796553733 : Int) * 98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192 * 735133198201 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P08LogY) * q11EdgeS000G012082P08LogP6) / ((1 : Rat) - (q11EdgeS000G012082P08LogY ^ 2))))) + ((q11EdgeS000G012082P08LogUp - q11EdgeS000G012082P08LogDown) / q11EdgeS000G012082P08LogDown)) = N3.frac (-39719122863109638666694595950920784735485642431768756583713384199838959406382559675541901010276770615788160862208288518324216811786035367881286169939554796553733) (98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G012082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (47046647234804048442810231121237662139775808788583256729959230186377168756445918105343130328403091497271479890795853272707212162337040826441925014659792896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39719122863109638666694595950920784735485642431768756583713384199838959406382559675541901010276770615788160862208288518324216811786035367881286169939554796553733 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192) * (47046647234804048442810231121237662139775808788583256729959230186377168756445918105343130328403091497271479890795853272707212162337040826441925014659792896000000000000000000000 : Int) = (13670697213236803497886444239374845285686343605633065893337009464689266330541529079136185993232371468851267416085097285611414914650509358351041516487847649344742893093727278903 : Int) * 98663970341763779799936361816365805631755116952594954017747459503821252211918070046456556454471200139685878595942305282564475400669449843254335928343813991432192 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P08LogY) * q11EdgeS000G012082P08LogP6) / ((1 : Rat) - (q11EdgeS000G012082P08LogY ^ 2))))) + ((q11EdgeS000G012082P08LogUp - q11EdgeS000G012082P08LogDown) / q11EdgeS000G012082P08LogDown)) + ((q11EdgeS000G012082P08LogK : Rat) * L2.hi)) = N3.frac (13670697213236803497886444239374845285686343605633065893337009464689266330541529079136185993232371468851267416085097285611414914650509358351041516487847649344742893093727278903) (47046647234804048442810231121237662139775808788583256729959230186377168756445918105343130328403091497271479890795853272707212162337040826441925014659792896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (47046647234804048442810231121237662139775808788583256729959230186377168756445918105343130328403091497271479890795853272707212162337040826441925014659792896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319493338377 : Int) * 47046647234804048442810231121237662139775808788583256729959230186377168756445918105343130328403091497271479890795853272707212162337040826441925014659792896000000000000000000000 ≤ (13670697066592579458098104544537755582895622076889402893534798798280892835903490356713937387616084351641351115586328776764044725333541910418232958779615093004145580200649517257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29194089347797808449770229379402785055108309333604209847839599232455524619636717739005923841855045468687320506257547591271450572194415809385404097256967010492107411712672530432 rfl
  have hInt115 : (13670697066592579458098104544537755582895622076889402893534798798280892835903490356713937387616084351641351115586328776764044725333541910418232958779615093004145580200649517257 : Int) * 1099511627776 < ((319493338377 : Int)+1) * 47046647234804048442810231121237662139775808788583256729959230186377168756445918105343130328403091497271479890795853272707212162337040826441925014659792896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17852557887006239993040001741834877084667499454979046882119630953921644136809200366337206486548046028584159384538305681435761590142625017056520917402825885507892588287327469567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P08LogY) * q11EdgeS000G012082P08LogP6) / ((1 : Rat) - (q11EdgeS000G012082P08LogY ^ 2))))) + ((q11EdgeS000G012082P08LogK : Rat) * L2.lo))) = N3.frac (319493338377) 1099511627776 := root129_rdn_cert (319493338377 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (47046647234804048442810231121237662139775808788583256729959230186377168756445918105343130328403091497271479890795853272707212162337040826441925014659792896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319493341805 : Int)-1) * 47046647234804048442810231121237662139775808788583256729959230186377168756445918105343130328403091497271479890795853272707212162337040826441925014659792896000000000000000000000 < (13670697213236803497886444239374845285686343605633065893337009464689266330541529079136185993232371468851267416085097285611414914650509358351041516487847649344742893093727278903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37363493610431763313871779151888909981883668016095212143498215163941759898081364687408392305314059369442658595048636416411534535762367154069988956154493789691628961652673609727 rfl
  have hInt119 : (13670697213236803497886444239374845285686343605633065893337009464689266330541529079136185993232371468851267416085097285611414914650509358351041516487847649344742893093727278903 : Int) * 1099511627776 ≤ (319493341805 : Int) * 47046647234804048442810231121237662139775808788583256729959230186377168756445918105343130328403091497271479890795853272707212162337040826441925014659792896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9683153624372285128938451969348752157892140772488044586461015022435408858364553417934738023089032127828821295747216856295677626574673672371936058505299106308371038347326390272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P08LogY) * q11EdgeS000G012082P08LogP6) / ((1 : Rat) - (q11EdgeS000G012082P08LogY ^ 2))))) + ((q11EdgeS000G012082P08LogUp - q11EdgeS000G012082P08LogDown) / q11EdgeS000G012082P08LogDown)) + ((q11EdgeS000G012082P08LogK : Rat) * L2.hi))) = N3.frac (319493341805) 1099511627776 := root129_rup_cert (319493341805 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G012082P08LogPositive.lo = N3.frac (319493338377) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G012082P08LogPositive.hi = N3.frac (319493341805) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319493338377 : Int) * 1099511627776 = (319493338377 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P08LogY) * q11EdgeS000G012082P08LogP6) / ((1 : Rat) - (q11EdgeS000G012082P08LogY ^ 2))))) + ((q11EdgeS000G012082P08LogK : Rat) * L2.lo))) = q11EdgeS000G012082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319493341805 : Int) * 1099511627776 = (319493341805 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G012082P08LogY * q11EdgeS000G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P08LogY) * q11EdgeS000G012082P08LogP6) / ((1 : Rat) - (q11EdgeS000G012082P08LogY ^ 2))))) + ((q11EdgeS000G012082P08LogUp - q11EdgeS000G012082P08LogDown) / q11EdgeS000G012082P08LogDown)) + ((q11EdgeS000G012082P08LogK : Rat) * L2.hi))) = q11EdgeS000G012082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G012082P08LogValue : QI := ⟨((319493338377 : Rat) / 1099511627776), ((319493341805 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P08LogValue_exact : logI q11EdgeS000G012082P08LogArgument = q11EdgeS000G012082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082P08LogArgument q11EdgeS000G012082P08LogK q11EdgeS000G012082P08LogPositive q11EdgeS000G012082P08LogValue q11EdgeS000G012082P08LogK_exact q11EdgeS000G012082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P08LogArgument = N3.frac (2089758357998604713425077601328863251093761) (1562787274117795418332975970135994025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt7 : (0 : Int) * 1562787274117795418332975970135994025000000 < (2089758357998604713425077601328863251093761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2089758357998604713425077601328863251093760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P08LogPositive.lo = N3.frac (319493338377) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G012082P08LogPositive.hi = N3.frac (319493341805) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G012082P08LogValue.lo = N3.frac (319493338377) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G012082P08LogValue.hi = N3.frac (319493341805) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319493338377 : Int) * 1099511627776 = (319493338377 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G012082P08LogPositive.lo = q11EdgeS000G012082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319493341805 : Int) * 1099511627776 = (319493341805 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G012082P08LogPositive.hi = q11EdgeS000G012082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082P08AtanMagnitude : Rat := ((1445339110906848834431 : Rat) / 27444716825000000000)
def q11EdgeS000G012082P08AtanReduced : Rat := ((27444716825000000000 : Rat) / 1445339110906848834431)
def q11EdgeS000G012082P08AtanRatio : Rat := ((27444716825000000000 : Rat) / 1445339110906848834431)
def q11EdgeS000G012082P08AtanDown : Rat := ((5219499189 : Rat) / 274877906944)
def q11EdgeS000G012082P08AtanUp : Rat := ((20877996757 : Rat) / 1099511627776)
def q11EdgeS000G012082P08AtanIndex : Nat := 0
theorem q11EdgeS000G012082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082P08AtanArgument = q11EdgeS000G012082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082P08AtanArgument = N3.frac (1445339110906848834431) (27444716825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (0 : Int) * 27444716825000000000 ≤ (1445339110906848834431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445339110906848834431 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082P08AtanMagnitude = N3.frac (1445339110906848834431) (27444716825000000000) := rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1445339110906848834431 : Int) * 27444716825000000000 = (1445339110906848834431 : Int) * 27444716825000000000 := rfl
  have hBridge11 : q11EdgeS000G012082P08AtanArgument = q11EdgeS000G012082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082P08AtanMagnitude = q11EdgeS000G012082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G012082P08AtanMagnitude = N3.frac (1445339110906848834431) (27444716825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (1 : Int) * 27444716825000000000 < (1445339110906848834431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1417894394081848834430 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1445339110906848834431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1445339110906848834431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27444716825000000000 * (1445339110906848834431 : Int) = (27444716825000000000 : Int) * 1 * (1445339110906848834431 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082P08AtanMagnitude) = N3.frac (27444716825000000000) (1445339110906848834431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082P08AtanReduced = N3.frac (27444716825000000000) (1445339110906848834431) := rfl
  have hInt14 : (1445339110906848834431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1445339110906848834431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27444716825000000000 : Int) * 1445339110906848834431 = (27444716825000000000 : Int) * 1445339110906848834431 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082P08AtanMagnitude) = q11EdgeS000G012082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082P08AtanIndex_exact : atIdx q11EdgeS000G012082P08AtanReduced = q11EdgeS000G012082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G012082P08AtanReduced = N3.frac (27444716825000000000) (1445339110906848834431) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1445339110906848834431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1445339110906848834430 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27444716825000000000 : Int) * 8 < (1 : Int) * 1445339110906848834431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1225781376306848834430 rfl
  have hBridge13 : q11EdgeS000G012082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082P08AtanIndex]
theorem q11EdgeS000G012082P08AtanRatio_exact : (q11EdgeS000G012082P08AtanReduced - (q11EdgeS000G012082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082P08AtanReduced * ((q11EdgeS000G012082P08AtanIndex : Rat) / 4)) = q11EdgeS000G012082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G012082P08AtanReduced = N3.frac (27444716825000000000) (1445339110906848834431) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1445339110906848834431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1445339110906848834431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27444716825000000000 : Int) * 1 - (0 : Int) * 1445339110906848834431) * (1445339110906848834431 : Int) = (27444716825000000000 : Int) * 1445339110906848834431 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082P08AtanReduced - ((q11EdgeS000G012082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (27444716825000000000) (1445339110906848834431) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1445339110906848834431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27444716825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1445339110906848834431 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082P08AtanReduced * ((q11EdgeS000G012082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082P08AtanReduced * ((q11EdgeS000G012082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1445339110906848834431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1445339110906848834431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27444716825000000000 : Int) * 1 * (1445339110906848834431 : Int) = (27444716825000000000 : Int) * 1445339110906848834431 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P08AtanReduced - ((q11EdgeS000G012082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P08AtanReduced * ((q11EdgeS000G012082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27444716825000000000) (1445339110906848834431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082P08AtanRatio = N3.frac (27444716825000000000) (1445339110906848834431) := rfl
  have hInt35 : (1445339110906848834431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1445339110906848834431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27444716825000000000 : Int) * 1445339110906848834431 = (27444716825000000000 : Int) * 1445339110906848834431 := rfl
  have hBridge38 : ((q11EdgeS000G012082P08AtanReduced - ((q11EdgeS000G012082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P08AtanReduced * ((q11EdgeS000G012082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082P08AtanDown_exact : rdn q11EdgeS000G012082P08AtanRatio = q11EdgeS000G012082P08AtanDown := by
  have hBridge1 : q11EdgeS000G012082P08AtanRatio = N3.frac (27444716825000000000) (1445339110906848834431) := rfl
  have hInt2 : 0 < (1445339110906848834431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20877996756 : Int) * 1445339110906848834431 ≤ (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1274010347767200894164 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 < ((20877996756 : Int)+1) * 1445339110906848834431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171328763139647940266 rfl
  have hBridge5 : (rdn q11EdgeS000G012082P08AtanRatio) = N3.frac (20877996756) 1099511627776 := root129_rdn_cert (20877996756 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20877996756 : Int) * 274877906944 = (5219499189 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082P08AtanRatio) = q11EdgeS000G012082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082P08AtanUp_exact : rup q11EdgeS000G012082P08AtanRatio = q11EdgeS000G012082P08AtanUp := by
  have hBridge1 : q11EdgeS000G012082P08AtanRatio = N3.frac (27444716825000000000) (1445339110906848834431) := rfl
  have hInt2 : 0 < (1445339110906848834431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20877996757 : Int)-1) * 1445339110906848834431 < (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274010347767200894163 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 ≤ (20877996757 : Int) * 1445339110906848834431 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171328763139647940267 rfl
  have hBridge5 : (rup q11EdgeS000G012082P08AtanRatio) = N3.frac (20877996757) 1099511627776 := root129_rup_cert (20877996757 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P08AtanUp = N3.frac (20877996757) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20877996757 : Int) * 1099511627776 = (20877996757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082P08AtanRatio) = q11EdgeS000G012082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082P08AtanH0 : Rat := ((947996848353470999748199864054039127919927654893506587721929509178466106378226659138779100173643145225556546475839957 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G012082P08AtanH1 : Rat := ((12545427695557508503266753286728174056863720545959626437364691384531806738281179128103360739529 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G012082P08AtanH2 : Rat := ((33206102486232341909552157424557426529606606233036051865564022677739237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G012082P08AtanH3 : Rat := ((62781292612027779460858068354825382905710661975 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G012082P08AtanH4 : Rat := ((830891312439001812691007 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G012082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P08AtanP1 : Rat := ((27243171783971657721 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G012082P08AtanP2 : Rat := ((742190408850989475504906691812778913841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G012082P08AtanP3 : Rat := ((20219620804743664971917454326805858584854973466602601416361 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G012082P08AtanP4 : Rat := ((550846602990398916781568494617029469789315094054570152414676383046555701373281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G012082P08AtanP5 : Rat := ((15006808631884673544459634783393292140928703547648780892897485237620292960293882639025941786752601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G012082P08AtanP6 : Rat := ((408833065487622853891329508144464094355348770792419258528327344288017330836689120220176609385136475021452283278482321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G012082P08AtanH6_exact : hsum (-q11EdgeS000G012082P08AtanDown ^ 2) 6 0 = q11EdgeS000G012082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5219499189 : Int) * (5219499189 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08AtanDown ^ 2) = (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) := pow_two q11EdgeS000G012082P08AtanDown
  have hBridge8 : (q11EdgeS000G012082P08AtanDown ^ 2) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P08AtanDown ^ 2)) = N3.frac (-27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082P08AtanH5_exact : hsum (-q11EdgeS000G012082P08AtanDown ^ 2) 5 1 = q11EdgeS000G012082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5219499189 : Int) * (5219499189 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08AtanDown ^ 2) = (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) := pow_two q11EdgeS000G012082P08AtanDown
  have hBridge8 : (q11EdgeS000G012082P08AtanDown ^ 2) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P08AtanDown ^ 2)) = N3.frac (-27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-27243171783971657721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH6)) = q11EdgeS000G012082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P08AtanDown ^ 2) 5 0 q11EdgeS000G012082P08AtanH6 q11EdgeS000G012082P08AtanH5 q11EdgeS000G012082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d0c5947856537cbd : q11EdgeS000G012082P08AtanH4 = N3.frac (830891312439001812691007) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanH4_exact : hsum (-q11EdgeS000G012082P08AtanDown ^ 2) 4 2 = q11EdgeS000G012082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5219499189 : Int) * (5219499189 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08AtanDown ^ 2) = (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) := pow_two q11EdgeS000G012082P08AtanDown
  have hBridge8 : (q11EdgeS000G012082P08AtanDown ^ 2) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P08AtanDown ^ 2)) = N3.frac (-27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P08AtanH4 = N3.frac (830891312439001812691007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d0c5947856537cbd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-27243171783971657721 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-27243171783971657721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH5) = N3.frac (-27243171783971657721) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-27243171783971657721 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830891312439001812691007 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH5)) = N3.frac (830891312439001812691007) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830891312439001812691007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830891312439001812691007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH5)) = q11EdgeS000G012082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P08AtanDown ^ 2) 4 1 q11EdgeS000G012082P08AtanH5 q11EdgeS000G012082P08AtanH4 q11EdgeS000G012082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cd0151887ee01ee7 : q11EdgeS000G012082P08AtanH3 = N3.frac (62781292612027779460858068354825382905710661975) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanH3_exact : hsum (-q11EdgeS000G012082P08AtanDown ^ 2) 3 3 = q11EdgeS000G012082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5219499189 : Int) * (5219499189 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08AtanDown ^ 2) = (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) := pow_two q11EdgeS000G012082P08AtanDown
  have hBridge8 : (q11EdgeS000G012082P08AtanDown ^ 2) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P08AtanDown ^ 2)) = N3.frac (-27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P08AtanH3 = N3.frac (62781292612027779460858068354825382905710661975) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cd0151887ee01ee7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P08AtanH4 = N3.frac (830891312439001812691007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d0c5947856537cbd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-27243171783971657721 : Int) * (830891312439001812691007 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-2515123862065043672359185850343299304312783 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH4) = N3.frac (-2515123862065043672359185850343299304312783) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-2515123862065043672359185850343299304312783 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62781292612027779460858068354825382905710661975 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH4)) = N3.frac (62781292612027779460858068354825382905710661975) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62781292612027779460858068354825382905710661975 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62781292612027779460858068354825382905710661975 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH4)) = q11EdgeS000G012082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P08AtanDown ^ 2) 3 2 q11EdgeS000G012082P08AtanH4 q11EdgeS000G012082P08AtanH3 q11EdgeS000G012082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c7547420a91e50c5 : q11EdgeS000G012082P08AtanH2 = N3.frac (33206102486232341909552157424557426529606606233036051865564022677739237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanH2_exact : hsum (-q11EdgeS000G012082P08AtanDown ^ 2) 2 4 = q11EdgeS000G012082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5219499189 : Int) * (5219499189 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08AtanDown ^ 2) = (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) := pow_two q11EdgeS000G012082P08AtanDown
  have hBridge8 : (q11EdgeS000G012082P08AtanDown ^ 2) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P08AtanDown ^ 2)) = N3.frac (-27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P08AtanH2 = N3.frac (33206102486232341909552157424557426529606606233036051865564022677739237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c7547420a91e50c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P08AtanH3 = N3.frac (62781292612027779460858068354825382905710661975) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cd0151887ee01ee7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-27243171783971657721 : Int) * (62781292612027779460858068354825382905710661975 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-1710361539449263495521032530151692062871139106786686231125029858975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH3) = N3.frac (-1710361539449263495521032530151692062871139106786686231125029858975) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-1710361539449263495521032530151692062871139106786686231125029858975 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33206102486232341909552157424557426529606606233036051865564022677739237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH3)) = N3.frac (33206102486232341909552157424557426529606606233036051865564022677739237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33206102486232341909552157424557426529606606233036051865564022677739237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33206102486232341909552157424557426529606606233036051865564022677739237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH3)) = q11EdgeS000G012082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P08AtanDown ^ 2) 2 3 q11EdgeS000G012082P08AtanH3 q11EdgeS000G012082P08AtanH2 q11EdgeS000G012082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b278ca47b775f3f9 : q11EdgeS000G012082P08AtanH1 = N3.frac (12545427695557508503266753286728174056863720545959626437364691384531806738281179128103360739529) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanH1_exact : hsum (-q11EdgeS000G012082P08AtanDown ^ 2) 1 5 = q11EdgeS000G012082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5219499189 : Int) * (5219499189 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08AtanDown ^ 2) = (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) := pow_two q11EdgeS000G012082P08AtanDown
  have hBridge8 : (q11EdgeS000G012082P08AtanDown ^ 2) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P08AtanDown ^ 2)) = N3.frac (-27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P08AtanH1 = N3.frac (12545427695557508503266753286728174056863720545959626437364691384531806738281179128103360739529) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b278ca47b775f3f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P08AtanH2 = N3.frac (33206102486232341909552157424557426529606606233036051865564022677739237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c7547420a91e50c5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-27243171783971657721 : Int) * (33206102486232341909552157424557426529606606233036051865564022677739237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-904639554308596048957384624531805071108253007513622184644594497060689420324993995455698877 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH2) = N3.frac (-904639554308596048957384624531805071108253007513622184644594497060689420324993995455698877) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-904639554308596048957384624531805071108253007513622184644594497060689420324993995455698877 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12545427695557508503266753286728174056863720545959626437364691384531806738281179128103360739529 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH2)) = N3.frac (12545427695557508503266753286728174056863720545959626437364691384531806738281179128103360739529) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12545427695557508503266753286728174056863720545959626437364691384531806738281179128103360739529 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12545427695557508503266753286728174056863720545959626437364691384531806738281179128103360739529 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH2)) = q11EdgeS000G012082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P08AtanDown ^ 2) 1 4 q11EdgeS000G012082P08AtanH2 q11EdgeS000G012082P08AtanH1 q11EdgeS000G012082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_799b02c90d6f0e65 : q11EdgeS000G012082P08AtanH0 = N3.frac (947996848353470999748199864054039127919927654893506587721929509178466106378226659138779100173643145225556546475839957) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanH0_exact : hsum (-q11EdgeS000G012082P08AtanDown ^ 2) 0 6 = q11EdgeS000G012082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5219499189 : Int) * (5219499189 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P08AtanDown ^ 2) = (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) := pow_two q11EdgeS000G012082P08AtanDown
  have hBridge8 : (q11EdgeS000G012082P08AtanDown ^ 2) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P08AtanDown ^ 2)) = N3.frac (-27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P08AtanH0 = N3.frac (947996848353470999748199864054039127919927654893506587721929509178466106378226659138779100173643145225556546475839957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_799b02c90d6f0e65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P08AtanH1 = N3.frac (12545427695557508503266753286728174056863720545959626437364691384531806738281179128103360739529) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b278ca47b775f3f9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-27243171783971657721 : Int) * (12545427695557508503266753286728174056863720545959626437364691384531806738281179128103360739529 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-113925747271156297264538355666579264803571302068222725576300861196573748424971198376681584525137381352939540917803 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH1) = N3.frac (-113925747271156297264538355666579264803571302068222725576300861196573748424971198376681584525137381352939540917803) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-113925747271156297264538355666579264803571302068222725576300861196573748424971198376681584525137381352939540917803 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947996848353470999748199864054039127919927654893506587721929509178466106378226659138779100173643145225556546475839957 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH1)) = N3.frac (947996848353470999748199864054039127919927654893506587721929509178466106378226659138779100173643145225556546475839957) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947996848353470999748199864054039127919927654893506587721929509178466106378226659138779100173643145225556546475839957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947996848353470999748199864054039127919927654893506587721929509178466106378226659138779100173643145225556546475839957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P08AtanDown ^ 2)) * q11EdgeS000G012082P08AtanH1)) = q11EdgeS000G012082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P08AtanDown ^ 2) 0 5 q11EdgeS000G012082P08AtanH1 q11EdgeS000G012082P08AtanH0 q11EdgeS000G012082P08AtanH1_exact hBridge33
theorem q11EdgeS000G012082P08AtanP0_exact : (q11EdgeS000G012082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G012082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_44d9f3488fab9211 : q11EdgeS000G012082P08AtanP1 = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanP1_exact : (q11EdgeS000G012082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G012082P08AtanP1 = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_44d9f3488fab9211
  have hBridge2 : q11EdgeS000G012082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5219499189 : Int) * (5219499189 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P08AtanDown ^ 2) = (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) := pow_two q11EdgeS000G012082P08AtanDown
  have hBridge10 : (q11EdgeS000G012082P08AtanDown ^ 2) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (27243171783971657721 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P08AtanP0 * (q11EdgeS000G012082P08AtanDown ^ 2)) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27243171783971657721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (27243171783971657721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P08AtanP0 * (q11EdgeS000G012082P08AtanDown ^ 2)) = q11EdgeS000G012082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P08AtanDown ^ 2) 0 q11EdgeS000G012082P08AtanP0 q11EdgeS000G012082P08AtanP1 q11EdgeS000G012082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d90bd3d5017b5c45 : q11EdgeS000G012082P08AtanP2 = N3.frac (742190408850989475504906691812778913841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanP2_exact : (q11EdgeS000G012082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G012082P08AtanP2 = N3.frac (742190408850989475504906691812778913841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d90bd3d5017b5c45
  have hBridge2 : q11EdgeS000G012082P08AtanP1 = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_44d9f3488fab9211
  have hBridge3 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5219499189 : Int) * (5219499189 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P08AtanDown ^ 2) = (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) := pow_two q11EdgeS000G012082P08AtanDown
  have hBridge10 : (q11EdgeS000G012082P08AtanDown ^ 2) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27243171783971657721 : Int) * (27243171783971657721 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (742190408850989475504906691812778913841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P08AtanP1 * (q11EdgeS000G012082P08AtanDown ^ 2)) = N3.frac (742190408850989475504906691812778913841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (742190408850989475504906691812778913841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (742190408850989475504906691812778913841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P08AtanP1 * (q11EdgeS000G012082P08AtanDown ^ 2)) = q11EdgeS000G012082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P08AtanDown ^ 2) 1 q11EdgeS000G012082P08AtanP1 q11EdgeS000G012082P08AtanP2 q11EdgeS000G012082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da844934af9b741b : q11EdgeS000G012082P08AtanP3 = N3.frac (20219620804743664971917454326805858584854973466602601416361) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanP3_exact : (q11EdgeS000G012082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G012082P08AtanP3 = N3.frac (20219620804743664971917454326805858584854973466602601416361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_da844934af9b741b
  have hBridge2 : q11EdgeS000G012082P08AtanP2 = N3.frac (742190408850989475504906691812778913841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d90bd3d5017b5c45
  have hBridge3 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5219499189 : Int) * (5219499189 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P08AtanDown ^ 2) = (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) := pow_two q11EdgeS000G012082P08AtanDown
  have hBridge10 : (q11EdgeS000G012082P08AtanDown ^ 2) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (742190408850989475504906691812778913841 : Int) * (27243171783971657721 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (20219620804743664971917454326805858584854973466602601416361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P08AtanP2 * (q11EdgeS000G012082P08AtanDown ^ 2)) = N3.frac (20219620804743664971917454326805858584854973466602601416361) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20219620804743664971917454326805858584854973466602601416361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (20219620804743664971917454326805858584854973466602601416361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P08AtanP2 * (q11EdgeS000G012082P08AtanDown ^ 2)) = q11EdgeS000G012082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P08AtanDown ^ 2) 2 q11EdgeS000G012082P08AtanP2 q11EdgeS000G012082P08AtanP3 q11EdgeS000G012082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e138f285c880e22a : q11EdgeS000G012082P08AtanP4 = N3.frac (550846602990398916781568494617029469789315094054570152414676383046555701373281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanP4_exact : (q11EdgeS000G012082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G012082P08AtanP4 = N3.frac (550846602990398916781568494617029469789315094054570152414676383046555701373281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e138f285c880e22a
  have hBridge2 : q11EdgeS000G012082P08AtanP3 = N3.frac (20219620804743664971917454326805858584854973466602601416361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_da844934af9b741b
  have hBridge3 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5219499189 : Int) * (5219499189 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P08AtanDown ^ 2) = (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) := pow_two q11EdgeS000G012082P08AtanDown
  have hBridge10 : (q11EdgeS000G012082P08AtanDown ^ 2) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20219620804743664971917454326805858584854973466602601416361 : Int) * (27243171783971657721 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (550846602990398916781568494617029469789315094054570152414676383046555701373281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P08AtanP3 * (q11EdgeS000G012082P08AtanDown ^ 2)) = N3.frac (550846602990398916781568494617029469789315094054570152414676383046555701373281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (550846602990398916781568494617029469789315094054570152414676383046555701373281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (550846602990398916781568494617029469789315094054570152414676383046555701373281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P08AtanP3 * (q11EdgeS000G012082P08AtanDown ^ 2)) = q11EdgeS000G012082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P08AtanDown ^ 2) 3 q11EdgeS000G012082P08AtanP3 q11EdgeS000G012082P08AtanP4 q11EdgeS000G012082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_192c514c887a9750 : q11EdgeS000G012082P08AtanP5 = N3.frac (15006808631884673544459634783393292140928703547648780892897485237620292960293882639025941786752601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanP5_exact : (q11EdgeS000G012082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G012082P08AtanP5 = N3.frac (15006808631884673544459634783393292140928703547648780892897485237620292960293882639025941786752601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_192c514c887a9750
  have hBridge2 : q11EdgeS000G012082P08AtanP4 = N3.frac (550846602990398916781568494617029469789315094054570152414676383046555701373281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e138f285c880e22a
  have hBridge3 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5219499189 : Int) * (5219499189 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P08AtanDown ^ 2) = (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) := pow_two q11EdgeS000G012082P08AtanDown
  have hBridge10 : (q11EdgeS000G012082P08AtanDown ^ 2) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (550846602990398916781568494617029469789315094054570152414676383046555701373281 : Int) * (27243171783971657721 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (15006808631884673544459634783393292140928703547648780892897485237620292960293882639025941786752601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P08AtanP4 * (q11EdgeS000G012082P08AtanDown ^ 2)) = N3.frac (15006808631884673544459634783393292140928703547648780892897485237620292960293882639025941786752601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15006808631884673544459634783393292140928703547648780892897485237620292960293882639025941786752601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (15006808631884673544459634783393292140928703547648780892897485237620292960293882639025941786752601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P08AtanP4 * (q11EdgeS000G012082P08AtanDown ^ 2)) = q11EdgeS000G012082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P08AtanDown ^ 2) 4 q11EdgeS000G012082P08AtanP4 q11EdgeS000G012082P08AtanP5 q11EdgeS000G012082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_48b2c58731715cc2 : q11EdgeS000G012082P08AtanP6 = N3.frac (408833065487622853891329508144464094355348770792419258528327344288017330836689120220176609385136475021452283278482321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanP6_exact : (q11EdgeS000G012082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G012082P08AtanP6 = N3.frac (408833065487622853891329508144464094355348770792419258528327344288017330836689120220176609385136475021452283278482321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_48b2c58731715cc2
  have hBridge2 : q11EdgeS000G012082P08AtanP5 = N3.frac (15006808631884673544459634783393292140928703547648780892897485237620292960293882639025941786752601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_192c514c887a9750
  have hBridge3 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5219499189 : Int) * (5219499189 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (27243171783971657721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P08AtanDown ^ 2) = (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanDown) := pow_two q11EdgeS000G012082P08AtanDown
  have hBridge10 : (q11EdgeS000G012082P08AtanDown ^ 2) = N3.frac (27243171783971657721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15006808631884673544459634783393292140928703547648780892897485237620292960293882639025941786752601 : Int) * (27243171783971657721 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (408833065487622853891329508144464094355348770792419258528327344288017330836689120220176609385136475021452283278482321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P08AtanP5 * (q11EdgeS000G012082P08AtanDown ^ 2)) = N3.frac (408833065487622853891329508144464094355348770792419258528327344288017330836689120220176609385136475021452283278482321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (408833065487622853891329508144464094355348770792419258528327344288017330836689120220176609385136475021452283278482321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (408833065487622853891329508144464094355348770792419258528327344288017330836689120220176609385136475021452283278482321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P08AtanP5 * (q11EdgeS000G012082P08AtanDown ^ 2)) = q11EdgeS000G012082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P08AtanDown ^ 2) 5 q11EdgeS000G012082P08AtanP5 q11EdgeS000G012082P08AtanP6 q11EdgeS000G012082P08AtanP5_exact hBridge19
def q11EdgeS000G012082P08AtanSeries : QI := ⟨((4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899 : Rat) / (5005 * 2 ^ 494)), ((4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G012082P08AtanShifted : QI := ⟨((4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899 : Rat) / (5005 * 2 ^ 494)), ((4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G012082P08AtanPositive : QI := ⟨((7576883662757060749948678811828016175341941512346948362860745408081907851833085272331840527131216350143726381264058856645324000932934429139519481188558036004001869007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7576883662761501457755227097876214608353828833019678222896069966628777822997148099428209651897947546068501044058303983095420007816662827400986676183372426532549497649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G012082P08AtanValue : QI := ⟨((853116669069 : Rat) / 549755813888), ((426558334535 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d1699714dfc32012 : q11EdgeS000G012082P08AtanSeries.lo = N3.frac (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b021c8c1524b4e4 : q11EdgeS000G012082P08AtanSeries.hi = N3.frac (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanSeries_exact : atser q11EdgeS000G012082P08AtanRatio = q11EdgeS000G012082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082P08AtanRatio q11EdgeS000G012082P08AtanDown q11EdgeS000G012082P08AtanUp q11EdgeS000G012082P08AtanH0 q11EdgeS000G012082P08AtanP6 q11EdgeS000G012082P08AtanSeries
    q11EdgeS000G012082P08AtanDown_exact q11EdgeS000G012082P08AtanUp_exact q11EdgeS000G012082P08AtanH0_exact q11EdgeS000G012082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P08AtanDown = N3.frac (5219499189) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G012082P08AtanUp = N3.frac (20877996757) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082P08AtanH0 = N3.frac (947996848353470999748199864054039127919927654893506587721929509178466106378226659138779100173643145225556546475839957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_799b02c90d6f0e65
  have hBridge7 : q11EdgeS000G012082P08AtanP6 = N3.frac (408833065487622853891329508144464094355348770792419258528327344288017330836689120220176609385136475021452283278482321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_48b2c58731715cc2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (5219499189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5219499189 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (5219499189 : Int) * (947996848353470999748199864054039127919927654893506587721929509178466106378226659138779100173643145225556546475839957 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (4948068781155497868520748394639967480352329651655329515980768430672171898505141774633036951806480155680201616404287463655294873 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanH0) = N3.frac (4948068781155497868520748394639967480352329651655329515980768430672171898505141774633036951806480155680201616404287463655294873) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5219499189 : Int) * (408833065487622853891329508144464094355348770792419258528327344288017330836689120220176609385136475021452283278482321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2133903853749031375423659861891799235327362386963179207236585907037830240720043554434335314122489620028788950174236735610337669 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanP6) = N3.frac (2133903853749031375423659861891799235327362386963179207236585907037830240720043554434335314122489620028788950174236735610337669) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2133903853749031375423659861891799235327362386963179207236585907037830240720043554434335314122489620028788950174236735610337669 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2133903853749031375423659861891799235327362386963179207236585907037830240720043554434335314122489620028788950174236735610337669 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanP6) / (13 : Rat)) = N3.frac (2133903853749031375423659861891799235327362386963179207236585907037830240720043554434335314122489620028788950174236735610337669) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((4948068781155497868520748394639967480352329651655329515980768430672171898505141774633036951806480155680201616404287463655294873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2133903853749031375423659861891799235327362386963179207236585907037830240720043554434335314122489620028788950174236735610337669 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanH0) - ((q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanP6) / (13 : Rat))) = N3.frac (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((4948068781155497868520748394639967480352329651655329515980768430672171898505141774633036951806480155680201616404287463655294873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2133903853749031375423659861891799235327362386963179207236585907037830240720043554434335314122489620028788950174236735610337669 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (4860251586748975184955044856135936021336828689116102458142965932418839381807511299432657895910527445308104896902992677081419495058713143198501441569029 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanH0) + ((q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanP6) / (13 : Rat))) = N3.frac (4860251586748975184955044856135936021336828689116102458142965932418839381807511299432657895910527445308104896902992677081419495058713143198501441569029) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20877996757 : Int) * 274877906944 - (5219499189 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G012082P08AtanUp - q11EdgeS000G012082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((4860251586748975184955044856135936021336828689116102458142965932418839381807511299432657895910527445308104896902992677081419495058713143198501441569029 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanH0) + ((q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P08AtanUp - q11EdgeS000G012082P08AtanDown)) = N3.frac (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082P08AtanSeries.lo = N3.frac (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d1699714dfc32012
  have hBridge52 : q11EdgeS000G012082P08AtanSeries.hi = N3.frac (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b021c8c1524b4e4
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanH0) - ((q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanP6) / (13 : Rat))) = q11EdgeS000G012082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanH0) + ((q11EdgeS000G012082P08AtanDown * q11EdgeS000G012082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P08AtanUp - q11EdgeS000G012082P08AtanDown)) = q11EdgeS000G012082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e7b1c01be60b363e : q11EdgeS000G012082P08AtanShifted.lo = N3.frac (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20a17296e6b0c027 : q11EdgeS000G012082P08AtanShifted.hi = N3.frac (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanShifted_exact : atanS q11EdgeS000G012082P08AtanReduced = q11EdgeS000G012082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082P08AtanReduced q11EdgeS000G012082P08AtanRatio q11EdgeS000G012082P08AtanIndex q11EdgeS000G012082P08AtanSeries q11EdgeS000G012082P08AtanShifted
    q11EdgeS000G012082P08AtanIndex_exact q11EdgeS000G012082P08AtanRatio_exact q11EdgeS000G012082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P08AtanSeries.lo = N3.frac (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d1699714dfc32012
  have hBridge5 : q11EdgeS000G012082P08AtanSeries.hi = N3.frac (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b021c8c1524b4e4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082P08AtanSeries.lo) = N3.frac (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082P08AtanSeries.hi) = N3.frac (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082P08AtanShifted.lo = N3.frac (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e7b1c01be60b363e
  have hBridge17 : q11EdgeS000G012082P08AtanShifted.hi = N3.frac (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_20a17296e6b0c027
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082P08AtanSeries.lo) = q11EdgeS000G012082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082P08AtanSeries.hi) = q11EdgeS000G012082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_48a3138874d078d2 : q11EdgeS000G012082P08AtanPositive.lo = N3.frac (7576883662757060749948678811828016175341941512346948362860745408081907851833085272331840527131216350143726381264058856645324000932934429139519481188558036004001869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0c35764e8a1c642 : q11EdgeS000G012082P08AtanPositive.hi = N3.frac (7576883662761501457755227097876214608353828833019678222896069966628777822997148099428209651897947546068501044058303983095420007816662827400986676183372426532549497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G012082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P08AtanPositive_exact : atanP q11EdgeS000G012082P08AtanMagnitude = q11EdgeS000G012082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082P08AtanMagnitude q11EdgeS000G012082P08AtanReduced q11EdgeS000G012082P08AtanShifted q11EdgeS000G012082P08AtanPositive
    q11EdgeS000G012082P08AtanReduced_exact q11EdgeS000G012082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P08AtanMagnitude = N3.frac (1445339110906848834431) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (1 : Int) * 27444716825000000000 < (1445339110906848834431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1417894394081848834430 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082P08AtanShifted.lo = N3.frac (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e7b1c01be60b363e
  have hBridge24 : q11EdgeS000G012082P08AtanShifted.hi = N3.frac (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_20a17296e6b0c027
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (4860251586981796165121413655316695423479514301560260858798327653488206322409053676201141518710372962672737642223416128002338677174382946792179288178949 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7576883662757060749948678811828016175341941512346948362860745408081907851833085272331840527131216350143726381264058856645324000932934429139519481188558036004001869007 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P08AtanShifted.hi) = N3.frac (7576883662757060749948678811828016175341941512346948362860745408081907851833085272331840527131216350143726381264058856645324000932934429139519481188558036004001869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (4860251586748975184953401750168549267177752471022445772731763863380877733817939128284238766625173011771190458711118360073997327567078980912081481563899 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7576883662761501457755227097876214608353828833019678222896069966628777822997148099428209651897947546068501044058303983095420007816662827400986676183372426532549497649 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P08AtanShifted.lo) = N3.frac (7576883662761501457755227097876214608353828833019678222896069966628777822997148099428209651897947546068501044058303983095420007816662827400986676183372426532549497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082P08AtanPositive.lo = N3.frac (7576883662757060749948678811828016175341941512346948362860745408081907851833085272331840527131216350143726381264058856645324000932934429139519481188558036004001869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_48a3138874d078d2
  have hBridge46 : q11EdgeS000G012082P08AtanPositive.hi = N3.frac (7576883662761501457755227097876214608353828833019678222896069966628777822997148099428209651897947546068501044058303983095420007816662827400986676183372426532549497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e0c35764e8a1c642
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7576883662757060749948678811828016175341941512346948362860745408081907851833085272331840527131216350143726381264058856645324000932934429139519481188558036004001869007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7576883662757060749948678811828016175341941512346948362860745408081907851833085272331840527131216350143726381264058856645324000932934429139519481188558036004001869007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P08AtanShifted.hi) = q11EdgeS000G012082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7576883662761501457755227097876214608353828833019678222896069966628777822997148099428209651897947546068501044058303983095420007816662827400986676183372426532549497649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7576883662761501457755227097876214608353828833019678222896069966628777822997148099428209651897947546068501044058303983095420007816662827400986676183372426532549497649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P08AtanShifted.lo) = q11EdgeS000G012082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082P08AtanValue_exact : atanI q11EdgeS000G012082P08AtanArgument = q11EdgeS000G012082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082P08AtanArgument q11EdgeS000G012082P08AtanMagnitude q11EdgeS000G012082P08AtanPositive q11EdgeS000G012082P08AtanValue
    q11EdgeS000G012082P08AtanMagnitude_exact q11EdgeS000G012082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P08AtanArgument = N3.frac (1445339110906848834431) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (0 : Int) * 27444716825000000000 ≤ (1445339110906848834431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445339110906848834431 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P08AtanPositive.lo = N3.frac (7576883662757060749948678811828016175341941512346948362860745408081907851833085272331840527131216350143726381264058856645324000932934429139519481188558036004001869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_48a3138874d078d2
  have hBridge10 : q11EdgeS000G012082P08AtanPositive.hi = N3.frac (7576883662761501457755227097876214608353828833019678222896069966628777822997148099428209651897947546068501044058303983095420007816662827400986676183372426532549497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e0c35764e8a1c642
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1706233338138 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7576883662757060749948678811828016175341941512346948362860745408081907851833085272331840527131216350143726381264058856645324000932934429139519481188558036004001869007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2786272345307056645342697156116314205509073737144530040357443171100093660372144332926189618878975427625198587746970641730933298754184915655570133805709442032894738432 rfl
  have hInt13 : (7576883662757060749948678811828016175341941512346948362860745408081907851833085272331840527131216350143726381264058856645324000932934429139519481188558036004001869007 : Int) * 1099511627776 < ((1706233338138 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2096337496671549954052582261107059969575843045367401400283207011063964324875645332293226645443767483516968221710104404391478300706701918081299344594290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G012082P08AtanPositive.lo) = N3.frac (1706233338138) 1099511627776 := root129_rdn_cert (1706233338138 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1706233338140 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7576883662761501457755227097876214608353828833019678222896069966628777822997148099428209651897947546068501044058303983095420007816662827400986676183372426532549497649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2786272372183946550744947212045662341192660735592952828054408173348936249385610659323826876444399651384995326589908555814434039636302108691871064438469607343075098623 rfl
  have hInt17 : (7576883662761501457755227097876214608353828833019678222896069966628777822997148099428209651897947546068501044058303983095420007816662827400986676183372426532549497649 : Int) * 1099511627776 ≤ (1706233338140 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2096337469794660048650332205177711833892256046918978612586242008815121735862179005895589387878343259757171482867166490307977559824584725044998413961530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G012082P08AtanPositive.hi) = N3.frac (1706233338140) 1099511627776 := root129_rup_cert (1706233338140 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082P08AtanValue.lo = N3.frac (853116669069) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G012082P08AtanValue.hi = N3.frac (426558334535) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706233338138 : Int) * 549755813888 = (853116669069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082P08AtanPositive.lo) = q11EdgeS000G012082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706233338140 : Int) * 274877906944 = (426558334535 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082P08AtanPositive.hi) = q11EdgeS000G012082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082P08 : EV := ⟨⟨((-65566570837 : Rat) / 68719476736), ((-524532565705 : Rat) / 549755813888)⟩, ⟨((319493338377 : Rat) / 2199023255552), ((319493341805 : Rat) / 2199023255552)⟩, ⟨((853116669069 : Rat) / 549755813888), ((426558334535 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G012082P08AtU_exact : edge q11EdgeS000G012082P08U q11EdgeS000G012082Y = q11EdgeS000G012082P08 := by
  refine q11Edge082_exact q11EdgeS000G012082P08U q11EdgeS000G012082Y q11EdgeS000G012082P08LogArgument q11EdgeS000G012082P08AtanArgument q11EdgeS000G012082P08LogValue q11EdgeS000G012082P08AtanValue q11EdgeS000G012082P08
    q11EdgeS000G012082P08LogArgument_exact q11EdgeS000G012082P08AtanArgument_exact q11EdgeS000G012082P08LogValue_exact q11EdgeS000G012082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P08U = N3.frac (1445339110906848834431) (1250114904365912845000) := rfl
  have hBridge5 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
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
  have hInt17 : 0 < (1250114904365912845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250114904365912844999 rfl
  have hInt18 : (0 : Int) * 1250114904365912845000 ≤ (1445339110906848834431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445339110906848834431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082P08LogValue.lo = N3.frac (319493338377) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G012082P08LogValue.hi = N3.frac (319493341805) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319493338377 : Int) * (2199023255552 : Int) = (319493338377 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.lo) = N3.frac (319493338377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319493341805 : Int) * (2199023255552 : Int) = (319493341805 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.hi) = N3.frac (319493341805) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082P08AtanValue.lo = N3.frac (853116669069) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G012082P08AtanValue.hi = N3.frac (426558334535) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319493338377 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879529917175 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879529917175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (109961269872512272106727774617600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1445339110906848834431 : Int) * (-1879529917175 : Int) * (109961269872512272106727774617600 : Int) = (-108662323976501509156733708730097 : Int) * 1250114904365912845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.lo) - (1 : Rat))) = N3.frac (-108662323976501509156733708730097) (109961269872512272106727774617600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (853116669069 : Int) * (2147681052197505314584526848 : Int) = (73167329379018566831015625 : Int) * 250022980873182569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082P08AtanValue.lo) = N3.frac (73167329379018566831015625) (2147681052197505314584526848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109961269872512272106727774617600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109961269872512272106727774617600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-108662323976501509156733708730097 : Int) * 2147681052197505314584526848 + (73167329379018566831015625 : Int) * 109961269872512272106727774617600) * (109961269872512272106727774617600 : Int) = (-104916156712295758534985708730097 : Int) * 109961269872512272106727774617600 * 2147681052197505314584526848 := rfl
  have hBridge57 : ((q11EdgeS000G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P08AtanValue.lo)) = N3.frac (-104916156712295758534985708730097) (109961269872512272106727774617600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319493341805 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879529913747 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879529913747) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1445339110906848834431 : Int) * (-1879529913747 : Int) * (2749031746812806802668194365440000 : Int) = (-2716558094457915256729664913822957 : Int) * 1250114904365912845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2716558094457915256729664913822957) (2749031746812806802668194365440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073840526098752657292263424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (426558334535 : Int) * (1073840526098752657292263424 : Int) = (36583664689552165785546875 : Int) * 250022980873182569 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082P08AtanValue.hi) = N3.frac (36583664689552165785546875) (1073840526098752657292263424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073840526098752657292263424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (94794198165958855264420495360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2716558094457915256729664913822957 : Int) * 1073840526098752657292263424 + (36583664689552165785546875 : Int) * 2749031746812806802668194365440000) * (94794198165958855264420495360000 : Int) = (-90444962512160748700643617718033 : Int) * 2749031746812806802668194365440000 * 1073840526098752657292263424 := rfl
  have hBridge77 : ((q11EdgeS000G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P08AtanValue.hi)) = N3.frac (-90444962512160748700643617718033) (94794198165958855264420495360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109961269872512272106727774617600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1049065133392 : Int) * 109961269872512272106727774617600 ≤ (-104916156712295758534985708730097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22579591058592089117889478524928 rfl
  have hInt80 : (-104916156712295758534985708730097 : Int) * 1099511627776 < ((-1049065133392 : Int)+1) * 109961269872512272106727774617600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87381678813920182988838296092671 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P08AtanValue.lo))) = N3.frac (-1049065133392) 1099511627776 := root129_rdn_cert (-1049065133392 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (94794198165958855264420495360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1049065131410 : Int)-1) * 94794198165958855264420495360000 < (-90444962512160748700643617718033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86838685968875061580177334075391 rfl
  have hInt84 : (-90444962512160748700643617718033 : Int) * 1099511627776 ≤ (-1049065131410 : Int) * 94794198165958855264420495360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7955512197083793684243161284608 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P08AtanValue.hi))) = N3.frac (-1049065131410) 1099511627776 := root129_rup_cert (-1049065131410 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082P08.g.lo = N3.frac (-65566570837) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1049065133392 : Int) * 68719476736 = (-65566570837 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P08AtanValue.lo))) = q11EdgeS000G012082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082P08.g.hi = N3.frac (-524532565705) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1049065131410 : Int) * 549755813888 = (-524532565705 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P08AtanValue.hi))) = q11EdgeS000G012082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082P08.l.lo = N3.frac (319493338377) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319493338377 : Int) * 2199023255552 = (319493338377 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.lo) = q11EdgeS000G012082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082P08.l.hi = N3.frac (319493341805) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319493341805 : Int) * 2199023255552 = (319493341805 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P08LogValue.hi) = q11EdgeS000G012082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082P08.a.lo = N3.frac (853116669069) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853116669069 : Int) * 549755813888 = (853116669069 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G012082P08AtanValue.lo = q11EdgeS000G012082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082P08.a.hi = N3.frac (426558334535) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (426558334535 : Int) * 274877906944 = (426558334535 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G012082P08AtanValue.hi = q11EdgeS000G012082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082P08_exact : edge (q11EdgeS000G012082X - pinnedEdge 8) q11EdgeS000G012082Y = q11EdgeS000G012082P08 := by
  rw [q11EdgeS000G012082P08U_exact]
  exact q11EdgeS000G012082P08AtU_exact

end Li2Lean.P0.Q11Data
end
