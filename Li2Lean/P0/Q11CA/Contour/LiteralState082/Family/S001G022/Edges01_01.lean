/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G022.Coordinates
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
def q11EdgeS001G022082P01U : Rat := ((317217385512574808903 : Rat) / 156609604888471422500)
def q11EdgeS001G022082P01LogArgument : Rat := ((100921526545751160433815754531946968063409 : Rat) / 24526568343323132075464848599173506250000)
def q11EdgeS001G022082P01AtanArgument : Rat := ((317217385512574808903 : Rat) / 17165572356250000000)
theorem q11EdgeS001G022082P01U_exact : q11EdgeS001G022082X - pinnedEdge 1 = q11EdgeS001G022082P01U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 32 - (12 : Int) * 313219209776942845000) * (156609604888471422500 : Int) = (317217385512574808903 : Int) * 313219209776942845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G022082X - pinnedEdge 1) = N3.frac (317217385512574808903) (156609604888471422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082P01U = N3.frac (317217385512574808903) (156609604888471422500) := rfl
  have hInt9 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (317217385512574808903 : Int) * 156609604888471422500 = (317217385512574808903 : Int) * 156609604888471422500 := rfl
  have hBridge12 : (q11EdgeS001G022082X - pinnedEdge 1) = q11EdgeS001G022082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082P01LogArgument_exact : q11EdgeS001G022082P01U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082P01LogArgument := by
  have hBridge1 : q11EdgeS001G022082P01U = N3.frac (317217385512574808903) (156609604888471422500) := rfl
  have hInt2 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317217385512574808903 : Int) * (317217385512574808903 : Int) * (24526568343323132075464848599173506250000 : Int) = (100626869671433506256901692031946968063409 : Int) * 156609604888471422500 * 156609604888471422500 := rfl
  have hBridge6 : (q11EdgeS001G022082P01U * q11EdgeS001G022082P01U) = N3.frac (100626869671433506256901692031946968063409) (24526568343323132075464848599173506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01U ^ 2) = (q11EdgeS001G022082P01U * q11EdgeS001G022082P01U) := pow_two q11EdgeS001G022082P01U
  have hBridge8 : (q11EdgeS001G022082P01U ^ 2) = N3.frac (100626869671433506256901692031946968063409) (24526568343323132075464848599173506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt10 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6866228942500000 : Int) * (6866228942500000 : Int) * (3924250934931701132074375775867761 : Int) = (47145099890824668306250000000000 : Int) * 62643841955388569 * 62643841955388569 := rfl
  have hBridge14 : (q11EdgeS001G022082Y * q11EdgeS001G022082Y) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G022082Y ^ 2) = (q11EdgeS001G022082Y * q11EdgeS001G022082Y) := pow_two q11EdgeS001G022082Y
  have hBridge16 : (q11EdgeS001G022082Y ^ 2) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := hBridge15.trans hBridge14
  have hInt17 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100626869671433506256901692031946968063409 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 24526568343323132075464848599173506250000) * (24526568343323132075464848599173506250000 : Int) = (100921526545751160433815754531946968063409 : Int) * 24526568343323132075464848599173506250000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082P01U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (100921526545751160433815754531946968063409) (24526568343323132075464848599173506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082P01LogArgument = N3.frac (100921526545751160433815754531946968063409) (24526568343323132075464848599173506250000) := rfl
  have hInt23 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100921526545751160433815754531946968063409 : Int) * 24526568343323132075464848599173506250000 = (100921526545751160433815754531946968063409 : Int) * 24526568343323132075464848599173506250000 := rfl
  have hBridge26 : ((q11EdgeS001G022082P01U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082P01AtanArgument_exact : q11EdgeS001G022082P01U / q11EdgeS001G022082Y = q11EdgeS001G022082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G022082P01U = N3.frac (317217385512574808903) (156609604888471422500) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17165572356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317217385512574808903 : Int) * 62643841955388569 * (17165572356250000000 : Int) = (317217385512574808903 : Int) * 156609604888471422500 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082P01U / q11EdgeS001G022082Y) = N3.frac (317217385512574808903) (17165572356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082P01AtanArgument = N3.frac (317217385512574808903) (17165572356250000000) := rfl
  have hInt10 : (17165572356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17165572356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317217385512574808903 : Int) * 17165572356250000000 = (317217385512574808903 : Int) * 17165572356250000000 := rfl
  have hBridge13 : (q11EdgeS001G022082P01U / q11EdgeS001G022082Y) = q11EdgeS001G022082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082P01LogK : Int := 2
def q11EdgeS001G022082P01LogDown : Rat := ((1131063163593 : Rat) / 1099511627776)
def q11EdgeS001G022082P01LogUp : Rat := ((565531581797 : Rat) / 549755813888)
def q11EdgeS001G022082P01LogY : Rat := ((31551535817 : Rat) / 2230574791369)
theorem q11EdgeS001G022082P01LogK_exact : logRed q11EdgeS001G022082P01LogArgument = q11EdgeS001G022082P01LogK := by
  have hBridge1 : q11EdgeS001G022082P01LogArgument = N3.frac (100921526545751160433815754531946968063409) (24526568343323132075464848599173506250000) := rfl
  have hInt2 : (24526568343323132075464848599173506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10734635016198111579668017674635651827489 : Int) * 100921526545751160433815754531946968063409 + (-44170702463604518173264368996852722443933 : Int) * 24526568343323132075464848599173506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082P01LogArgument.num = (100921526545751160433815754531946968063409 : Int) ∧ q11EdgeS001G022082P01LogArgument.den = (24526568343323132075464848599173506250000 : Nat) := N3.canonical hInt2 (10734635016198111579668017674635651827489) (-44170702463604518173264368996852722443933) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 100921526545751160433815754531946968063409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (100921526545751160433815754531946968063409 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 100921526545751160433815754531946968063409 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24526568343323132075464848599173506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24526568343323132075464848599173506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24526568343323132075464848599173506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100921526545751160433815754531946968063409 : Int) * 1 * (98106273373292528301859394396694025000000 : Int) = (100921526545751160433815754531946968063409 : Int) * 24526568343323132075464848599173506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082P01LogArgument / pow2z (2 : Int)) = N3.frac (100921526545751160433815754531946968063409) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (100921526545751160433815754531946968063409 : Int) * 3 ≤ (4 : Int) * 98106273373292528301859394396694025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89660513855916631905990313990935195809773 rfl
  have hBridge42 : (q11EdgeS001G022082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt45 : (2 : Int) * 98106273373292528301859394396694025000000 ≤ (100921526545751160433815754531946968063409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106552032890668424697728474802452854190227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G022082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G022082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 100921526545751160433815754531946968063409 : Int) - (Nat.log2 24526568343323132075464848599173506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G022082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G022082P01LogDown_exact : rdn (q11EdgeS001G022082P01LogArgument / pow2z q11EdgeS001G022082P01LogK) = q11EdgeS001G022082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G022082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P01LogArgument = N3.frac (100921526545751160433815754531946968063409) (24526568343323132075464848599173506250000) := rfl
  have hInt10 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100921526545751160433815754531946968063409 : Int) * 1 * (98106273373292528301859394396694025000000 : Int) = (100921526545751160433815754531946968063409 : Int) * 24526568343323132075464848599173506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P01LogArgument / pow2z q11EdgeS001G022082P01LogK) = N3.frac (100921526545751160433815754531946968063409) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98106273373292528301859394396694025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1131063163593 : Int) * 98106273373292528301859394396694025000000 ≤ (100921526545751160433815754531946968063409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41706049495111889702818312966084148648384 rfl
  have hInt18 : (100921526545751160433815754531946968063409 : Int) * 1099511627776 < ((1131063163593 : Int)+1) * 98106273373292528301859394396694025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56400223878180638599041081430609876351615 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082P01LogArgument / pow2z q11EdgeS001G022082P01LogK)) = N3.frac (1131063163593) 1099511627776 := root129_rdn_cert (1131063163593 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P01LogDown = N3.frac (1131063163593) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131063163593 : Int) * 1099511627776 = (1131063163593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082P01LogArgument / pow2z q11EdgeS001G022082P01LogK)) = q11EdgeS001G022082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P01LogUp_exact : rup (q11EdgeS001G022082P01LogArgument / pow2z q11EdgeS001G022082P01LogK) = q11EdgeS001G022082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G022082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P01LogArgument = N3.frac (100921526545751160433815754531946968063409) (24526568343323132075464848599173506250000) := rfl
  have hInt10 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100921526545751160433815754531946968063409 : Int) * 1 * (98106273373292528301859394396694025000000 : Int) = (100921526545751160433815754531946968063409 : Int) * 24526568343323132075464848599173506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P01LogArgument / pow2z q11EdgeS001G022082P01LogK) = N3.frac (100921526545751160433815754531946968063409) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98106273373292528301859394396694025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1131063163594 : Int)-1) * 98106273373292528301859394396694025000000 < (100921526545751160433815754531946968063409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41706049495111889702818312966084148648383 rfl
  have hInt18 : (100921526545751160433815754531946968063409 : Int) * 1099511627776 ≤ (1131063163594 : Int) * 98106273373292528301859394396694025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56400223878180638599041081430609876351616 rfl
  have hBridge19 : (rup (q11EdgeS001G022082P01LogArgument / pow2z q11EdgeS001G022082P01LogK)) = N3.frac (1131063163594) 1099511627776 := root129_rup_cert (1131063163594 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P01LogUp = N3.frac (565531581797) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131063163594 : Int) * 549755813888 = (565531581797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082P01LogArgument / pow2z q11EdgeS001G022082P01LogK)) = q11EdgeS001G022082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P01LogY_exact : logCoordinate q11EdgeS001G022082P01LogDown = q11EdgeS001G022082P01LogY := by
  have hBridge1 : q11EdgeS001G022082P01LogDown = N3.frac (1131063163593) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1131063163593 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (31551535817 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082P01LogDown - (1 : Rat)) = N3.frac (31551535817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1131063163593 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2230574791369 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082P01LogDown + (1 : Rat)) = N3.frac (2230574791369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31551535817 : Int) * 1099511627776 * (2230574791369 : Int) = (31551535817 : Int) * 1099511627776 * (2230574791369 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082P01LogDown - (1 : Rat)) / (q11EdgeS001G022082P01LogDown + (1 : Rat))) = N3.frac (31551535817) (2230574791369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082P01LogDown = ((q11EdgeS001G022082P01LogDown - (1 : Rat)) / (q11EdgeS001G022082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082P01LogDown = N3.frac (31551535817) (2230574791369) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt23 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31551535817 : Int) * 2230574791369 = (31551535817 : Int) * 2230574791369 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082P01LogDown = q11EdgeS001G022082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082P01LogH0 : Rat := ((10565744485227105773692214890836532798249451152446982620245486262586854876305128919359483133778501295337419808850991736407798828 : Rat) / 10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465)
def q11EdgeS001G022082P01LogH1 : Rat := ((707894345368901989942128030661383472353709414740856066823105037933207498331427983888851790153764674467 : Rat) / 2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065)
def q11EdgeS001G022082P01LogH2 : Rat := ((85368184553900111445006417612827600271636503094775106566185461377074045075808 : Rat) / 426779919802171516340084096313892421071579541154537403649817690617654523148665)
def q11EdgeS001G022082P01LogH3 : Rat := ((2451150309823738168781090071984575539461994347833935 : Rat) / 17155382026248181216841568474439012129919251954487253)
def q11EdgeS001G022082P01LogH4 : Rat := ((54739062393511139550553172 : Rat) / 492570926089194929812521939)
def q11EdgeS001G022082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P01LogP1 : Rat := ((995499412411433857489 : Rat) / 4975463899890857876894161)
def q11EdgeS001G022082P01LogP2 : Rat := ((991019080111510070583660412024278761385121 : Rat) / 24755241019117144613046996355611850115323595893921)
def q11EdgeS001G022082P01LogP3 : Rat := ((986558911939527972673591345586953305695744390968587309759021169 : Rat) / 123168808023714723330471600667790020511278366855566350259687645199900295281)
def q11EdgeS001G022082P01LogP4 : Rat := ((982118817145063615133542904955016278685616087544847127083308285314099642578480184641 : Rat) / 612821957914580044621125496374737896143460452840934195388348967063782004910832897604392531084754241)
def q11EdgeS001G022082P01LogP5 : Rat := ((977698705386123281018563616628183827142888187569048716238415053825599362786861411610747183877795600626449 : Rat) / 3049073528664427606100124702654983669557313705223263860850748115971923512867566090212823168081279908449915028106527052886801)
def q11EdgeS001G022082P01LogP6 : Rat := ((973298486727305309032504884158727224355935446144335375018842528759466975604809129072847542337250927072201844687601576990126561 : Rat) / 15170555269982692409890342366848215688957403568683474275270180807001766592549752292283708596265013080477845463359486756444087572615134543430990868961)
theorem q11EdgeS001G022082P01LogH6_exact : hsum (q11EdgeS001G022082P01LogY ^ 2) 6 0 = q11EdgeS001G022082P01LogH6 := by
  have hBridge1 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt2 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge6 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge8 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082P01LogH5_exact : hsum (q11EdgeS001G022082P01LogY ^ 2) 5 1 = q11EdgeS001G022082P01LogH5 := by
  have hBridge1 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt2 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge6 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge8 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (995499412411433857489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4975463899890857876894161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH6)) = q11EdgeS001G022082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P01LogY ^ 2) 5 0 q11EdgeS001G022082P01LogH6 q11EdgeS001G022082P01LogH5 q11EdgeS001G022082P01LogH6_exact hBridge32
theorem q11EdgeS001G022082P01LogH4_exact : hsum (q11EdgeS001G022082P01LogY ^ 2) 4 2 = q11EdgeS001G022082P01LogH4 := by
  have hBridge1 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt2 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge6 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge8 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P01LogH4 = N3.frac (54739062393511139550553172) (492570926089194929812521939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54730102898799436645835771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (995499412411433857489 : Int) * (1 : Int) * (54730102898799436645835771 : Int) = (995499412411433857489 : Int) * 4975463899890857876894161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH5) = N3.frac (995499412411433857489) (54730102898799436645835771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54730102898799436645835771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (492570926089194929812521939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54730102898799436645835771 + (995499412411433857489 : Int) * 9) * (492570926089194929812521939 : Int) = (54739062393511139550553172 : Int) * 9 * 54730102898799436645835771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH5)) = N3.frac (54739062393511139550553172) (492570926089194929812521939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (492570926089194929812521939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (492570926089194929812521939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54739062393511139550553172 : Int) * 492570926089194929812521939 = (54739062393511139550553172 : Int) * 492570926089194929812521939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH5)) = q11EdgeS001G022082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P01LogY ^ 2) 4 1 q11EdgeS001G022082P01LogH5 q11EdgeS001G022082P01LogH4 q11EdgeS001G022082P01LogH5_exact hBridge32
theorem q11EdgeS001G022082P01LogH3_exact : hsum (q11EdgeS001G022082P01LogY ^ 2) 3 3 = q11EdgeS001G022082P01LogH3 := by
  have hBridge1 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt2 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge6 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge8 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P01LogH3 = N3.frac (2451150309823738168781090071984575539461994347833935) (17155382026248181216841568474439012129919251954487253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P01LogH4 = N3.frac (54739062393511139550553172) (492570926089194929812521939) := rfl
  have hInt19 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (492570926089194929812521939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2450768860892597316691652639205573161417035993498179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (995499412411433857489 : Int) * (54739062393511139550553172 : Int) * (2450768860892597316691652639205573161417035993498179 : Int) = (54492704448693155633918968428911149279764905108 : Int) * 4975463899890857876894161 * 492570926089194929812521939 := rfl
  have hBridge23 : ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH4) = N3.frac (54492704448693155633918968428911149279764905108) (2450768860892597316691652639205573161417035993498179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2450768860892597316691652639205573161417035993498179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17155382026248181216841568474439012129919251954487253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2450768860892597316691652639205573161417035993498179 + (54492704448693155633918968428911149279764905108 : Int) * 7) * (17155382026248181216841568474439012129919251954487253 : Int) = (2451150309823738168781090071984575539461994347833935 : Int) * 7 * 2450768860892597316691652639205573161417035993498179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH4)) = N3.frac (2451150309823738168781090071984575539461994347833935) (17155382026248181216841568474439012129919251954487253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17155382026248181216841568474439012129919251954487253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17155382026248181216841568474439012129919251954487253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2451150309823738168781090071984575539461994347833935 : Int) * 17155382026248181216841568474439012129919251954487253 = (2451150309823738168781090071984575539461994347833935 : Int) * 17155382026248181216841568474439012129919251954487253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH4)) = q11EdgeS001G022082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P01LogY ^ 2) 3 2 q11EdgeS001G022082P01LogH4 q11EdgeS001G022082P01LogH3 q11EdgeS001G022082P01LogH4_exact hBridge32
theorem q11EdgeS001G022082P01LogH2_exact : hsum (q11EdgeS001G022082P01LogY ^ 2) 2 4 = q11EdgeS001G022082P01LogH2 := by
  have hBridge1 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt2 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge6 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge8 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P01LogH2 = N3.frac (85368184553900111445006417612827600271636503094775106566185461377074045075808) (426779919802171516340084096313892421071579541154537403649817690617654523148665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P01LogH3 = N3.frac (2451150309823738168781090071984575539461994347833935) (17155382026248181216841568474439012129919251954487253) := rfl
  have hInt19 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17155382026248181216841568474439012129919251954487253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85355983960434303268016819262778484214315908230907480729963538123530904629733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (995499412411433857489 : Int) * (2451150309823738168781090071984575539461994347833935 : Int) * (85355983960434303268016819262778484214315908230907480729963538123530904629733 : Int) = (2440118693161635397919670009823211464118972773525167244384650708628089215 : Int) * 4975463899890857876894161 * 17155382026248181216841568474439012129919251954487253 := rfl
  have hBridge23 : ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH3) = N3.frac (2440118693161635397919670009823211464118972773525167244384650708628089215) (85355983960434303268016819262778484214315908230907480729963538123530904629733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85355983960434303268016819262778484214315908230907480729963538123530904629733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (426779919802171516340084096313892421071579541154537403649817690617654523148665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85355983960434303268016819262778484214315908230907480729963538123530904629733 + (2440118693161635397919670009823211464118972773525167244384650708628089215 : Int) * 5) * (426779919802171516340084096313892421071579541154537403649817690617654523148665 : Int) = (85368184553900111445006417612827600271636503094775106566185461377074045075808 : Int) * 5 * 85355983960434303268016819262778484214315908230907480729963538123530904629733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH3)) = N3.frac (85368184553900111445006417612827600271636503094775106566185461377074045075808) (426779919802171516340084096313892421071579541154537403649817690617654523148665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (426779919802171516340084096313892421071579541154537403649817690617654523148665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (426779919802171516340084096313892421071579541154537403649817690617654523148665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85368184553900111445006417612827600271636503094775106566185461377074045075808 : Int) * 426779919802171516340084096313892421071579541154537403649817690617654523148665 = (85368184553900111445006417612827600271636503094775106566185461377074045075808 : Int) * 426779919802171516340084096313892421071579541154537403649817690617654523148665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH3)) = q11EdgeS001G022082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P01LogY ^ 2) 2 3 q11EdgeS001G022082P01LogH3 q11EdgeS001G022082P01LogH2 q11EdgeS001G022082P01LogH3_exact hBridge32
theorem q11EdgeS001G022082P01LogH1_exact : hsum (q11EdgeS001G022082P01LogY ^ 2) 1 5 = q11EdgeS001G022082P01LogH1 := by
  have hBridge1 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt2 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge6 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge8 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P01LogH1 = N3.frac (707894345368901989942128030661383472353709414740856066823105037933207498331427983888851790153764674467) (2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P01LogH2 = N3.frac (85368184553900111445006417612827600271636503094775106566185461377074045075808) (426779919802171516340084096313892421071579541154537403649817690617654523148665) := rfl
  have hInt19 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (426779919802171516340084096313892421071579541154537403649817690617654523148665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (995499412411433857489 : Int) * (85368184553900111445006417612827600271636503094775106566185461377074045075808 : Int) * (2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065 : Int) = (84983977562038404728082348561202308012591709577071149561980974539282659415987155778416750873526112 : Int) * 4975463899890857876894161 * 426779919802171516340084096313892421071579541154537403649817690617654523148665 := rfl
  have hBridge23 : ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH2) = N3.frac (84983977562038404728082348561202308012591709577071149561980974539282659415987155778416750873526112) (2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065 + (84983977562038404728082348561202308012591709577071149561980974539282659415987155778416750873526112 : Int) * 3) * (2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065 : Int) = (707894345368901989942128030661383472353709414740856066823105037933207498331427983888851790153764674467 : Int) * 3 * 2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH2)) = N3.frac (707894345368901989942128030661383472353709414740856066823105037933207498331427983888851790153764674467) (2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (707894345368901989942128030661383472353709414740856066823105037933207498331427983888851790153764674467 : Int) * 2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065 = (707894345368901989942128030661383472353709414740856066823105037933207498331427983888851790153764674467 : Int) * 2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH2)) = q11EdgeS001G022082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P01LogY ^ 2) 1 4 q11EdgeS001G022082P01LogH2 q11EdgeS001G022082P01LogH1 q11EdgeS001G022082P01LogH2_exact hBridge32
theorem q11EdgeS001G022082P01LogH0_exact : hsum (q11EdgeS001G022082P01LogY ^ 2) 0 6 = q11EdgeS001G022082P01LogH0 := by
  have hBridge1 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt2 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge6 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge8 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P01LogH0 = N3.frac (10565744485227105773692214890836532798249451152446982620245486262586854876305128919359483133778501295337419808850991736407798828) (10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P01LogH1 = N3.frac (707894345368901989942128030661383472353709414740856066823105037933207498331427983888851790153764674467) (2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065) := rfl
  have hInt19 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (995499412411433857489 : Int) * (707894345368901989942128030661383472353709414740856066823105037933207498331427983888851790153764674467 : Int) * (10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465 : Int) = (704708404864118555282796137014383233359163848373342397644040744139904219012416772050856376866412558464236461875498155033363 : Int) * 4975463899890857876894161 * 2123428084174019854612199844938466810137090469093836987020629170876004647016035990199220120208673445065 := rfl
  have hBridge23 : ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH1) = N3.frac (704708404864118555282796137014383233359163848373342397644040744139904219012416772050856376866412558464236461875498155033363) (10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465 + (704708404864118555282796137014383233359163848373342397644040744139904219012416772050856376866412558464236461875498155033363 : Int) * 1) * (10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465 : Int) = (10565744485227105773692214890836532798249451152446982620245486262586854876305128919359483133778501295337419808850991736407798828 : Int) * 1 * 10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH1)) = N3.frac (10565744485227105773692214890836532798249451152446982620245486262586854876305128919359483133778501295337419808850991736407798828) (10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10565744485227105773692214890836532798249451152446982620245486262586854876305128919359483133778501295337419808850991736407798828 : Int) * 10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465 = (10565744485227105773692214890836532798249451152446982620245486262586854876305128919359483133778501295337419808850991736407798828 : Int) * 10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P01LogY ^ 2) * q11EdgeS001G022082P01LogH1)) = q11EdgeS001G022082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P01LogY ^ 2) 0 5 q11EdgeS001G022082P01LogH1 q11EdgeS001G022082P01LogH0 q11EdgeS001G022082P01LogH1_exact hBridge32
theorem q11EdgeS001G022082P01LogP0_exact : (q11EdgeS001G022082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P01LogP0 := by
  have hBridge1 : q11EdgeS001G022082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082P01LogP1_exact : (q11EdgeS001G022082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P01LogP1 := by
  have hBridge1 : q11EdgeS001G022082P01LogP1 = N3.frac (995499412411433857489) (4975463899890857876894161) := rfl
  have hBridge2 : q11EdgeS001G022082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt4 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge8 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge10 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (995499412411433857489 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 1 * 4975463899890857876894161 := rfl
  have hBridge15 : (q11EdgeS001G022082P01LogP0 * (q11EdgeS001G022082P01LogY ^ 2)) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (995499412411433857489 : Int) * 4975463899890857876894161 = (995499412411433857489 : Int) * 4975463899890857876894161 := rfl
  have hBridge19 : (q11EdgeS001G022082P01LogP0 * (q11EdgeS001G022082P01LogY ^ 2)) = q11EdgeS001G022082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P01LogY ^ 2) 0 q11EdgeS001G022082P01LogP0 q11EdgeS001G022082P01LogP1 q11EdgeS001G022082P01LogP0_exact hBridge19
theorem q11EdgeS001G022082P01LogP2_exact : (q11EdgeS001G022082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P01LogP2 := by
  have hBridge1 : q11EdgeS001G022082P01LogP2 = N3.frac (991019080111510070583660412024278761385121) (24755241019117144613046996355611850115323595893921) := rfl
  have hBridge2 : q11EdgeS001G022082P01LogP1 = N3.frac (995499412411433857489) (4975463899890857876894161) := rfl
  have hBridge3 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt4 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge8 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge10 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge9.trans hBridge8
  have hInt11 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24755241019117144613046996355611850115323595893921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (995499412411433857489 : Int) * (995499412411433857489 : Int) * (24755241019117144613046996355611850115323595893921 : Int) = (991019080111510070583660412024278761385121 : Int) * 4975463899890857876894161 * 4975463899890857876894161 := rfl
  have hBridge15 : (q11EdgeS001G022082P01LogP1 * (q11EdgeS001G022082P01LogY ^ 2)) = N3.frac (991019080111510070583660412024278761385121) (24755241019117144613046996355611850115323595893921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24755241019117144613046996355611850115323595893921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24755241019117144613046996355611850115323595893921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (991019080111510070583660412024278761385121 : Int) * 24755241019117144613046996355611850115323595893921 = (991019080111510070583660412024278761385121 : Int) * 24755241019117144613046996355611850115323595893921 := rfl
  have hBridge19 : (q11EdgeS001G022082P01LogP1 * (q11EdgeS001G022082P01LogY ^ 2)) = q11EdgeS001G022082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P01LogY ^ 2) 1 q11EdgeS001G022082P01LogP1 q11EdgeS001G022082P01LogP2 q11EdgeS001G022082P01LogP1_exact hBridge19
theorem q11EdgeS001G022082P01LogP3_exact : (q11EdgeS001G022082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P01LogP3 := by
  have hBridge1 : q11EdgeS001G022082P01LogP3 = N3.frac (986558911939527972673591345586953305695744390968587309759021169) (123168808023714723330471600667790020511278366855566350259687645199900295281) := rfl
  have hBridge2 : q11EdgeS001G022082P01LogP2 = N3.frac (991019080111510070583660412024278761385121) (24755241019117144613046996355611850115323595893921) := rfl
  have hBridge3 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt4 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge8 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge10 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge9.trans hBridge8
  have hInt11 : (24755241019117144613046996355611850115323595893921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123168808023714723330471600667790020511278366855566350259687645199900295281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (991019080111510070583660412024278761385121 : Int) * (995499412411433857489 : Int) * (123168808023714723330471600667790020511278366855566350259687645199900295281 : Int) = (986558911939527972673591345586953305695744390968587309759021169 : Int) * 24755241019117144613046996355611850115323595893921 * 4975463899890857876894161 := rfl
  have hBridge15 : (q11EdgeS001G022082P01LogP2 * (q11EdgeS001G022082P01LogY ^ 2)) = N3.frac (986558911939527972673591345586953305695744390968587309759021169) (123168808023714723330471600667790020511278366855566350259687645199900295281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123168808023714723330471600667790020511278366855566350259687645199900295281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123168808023714723330471600667790020511278366855566350259687645199900295281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (986558911939527972673591345586953305695744390968587309759021169 : Int) * 123168808023714723330471600667790020511278366855566350259687645199900295281 = (986558911939527972673591345586953305695744390968587309759021169 : Int) * 123168808023714723330471600667790020511278366855566350259687645199900295281 := rfl
  have hBridge19 : (q11EdgeS001G022082P01LogP2 * (q11EdgeS001G022082P01LogY ^ 2)) = q11EdgeS001G022082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P01LogY ^ 2) 2 q11EdgeS001G022082P01LogP2 q11EdgeS001G022082P01LogP3 q11EdgeS001G022082P01LogP2_exact hBridge19
theorem q11EdgeS001G022082P01LogP4_exact : (q11EdgeS001G022082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P01LogP4 := by
  have hBridge1 : q11EdgeS001G022082P01LogP4 = N3.frac (982118817145063615133542904955016278685616087544847127083308285314099642578480184641) (612821957914580044621125496374737896143460452840934195388348967063782004910832897604392531084754241) := rfl
  have hBridge2 : q11EdgeS001G022082P01LogP3 = N3.frac (986558911939527972673591345586953305695744390968587309759021169) (123168808023714723330471600667790020511278366855566350259687645199900295281) := rfl
  have hBridge3 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt4 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge8 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge10 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge9.trans hBridge8
  have hInt11 : (123168808023714723330471600667790020511278366855566350259687645199900295281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (612821957914580044621125496374737896143460452840934195388348967063782004910832897604392531084754241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (986558911939527972673591345586953305695744390968587309759021169 : Int) * (995499412411433857489 : Int) * (612821957914580044621125496374737896143460452840934195388348967063782004910832897604392531084754241 : Int) = (982118817145063615133542904955016278685616087544847127083308285314099642578480184641 : Int) * 123168808023714723330471600667790020511278366855566350259687645199900295281 * 4975463899890857876894161 := rfl
  have hBridge15 : (q11EdgeS001G022082P01LogP3 * (q11EdgeS001G022082P01LogY ^ 2)) = N3.frac (982118817145063615133542904955016278685616087544847127083308285314099642578480184641) (612821957914580044621125496374737896143460452840934195388348967063782004910832897604392531084754241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (612821957914580044621125496374737896143460452840934195388348967063782004910832897604392531084754241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (612821957914580044621125496374737896143460452840934195388348967063782004910832897604392531084754241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (982118817145063615133542904955016278685616087544847127083308285314099642578480184641 : Int) * 612821957914580044621125496374737896143460452840934195388348967063782004910832897604392531084754241 = (982118817145063615133542904955016278685616087544847127083308285314099642578480184641 : Int) * 612821957914580044621125496374737896143460452840934195388348967063782004910832897604392531084754241 := rfl
  have hBridge19 : (q11EdgeS001G022082P01LogP3 * (q11EdgeS001G022082P01LogY ^ 2)) = q11EdgeS001G022082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P01LogY ^ 2) 3 q11EdgeS001G022082P01LogP3 q11EdgeS001G022082P01LogP4 q11EdgeS001G022082P01LogP3_exact hBridge19
theorem q11EdgeS001G022082P01LogP5_exact : (q11EdgeS001G022082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P01LogP5 := by
  have hBridge1 : q11EdgeS001G022082P01LogP5 = N3.frac (977698705386123281018563616628183827142888187569048716238415053825599362786861411610747183877795600626449) (3049073528664427606100124702654983669557313705223263860850748115971923512867566090212823168081279908449915028106527052886801) := rfl
  have hBridge2 : q11EdgeS001G022082P01LogP4 = N3.frac (982118817145063615133542904955016278685616087544847127083308285314099642578480184641) (612821957914580044621125496374737896143460452840934195388348967063782004910832897604392531084754241) := rfl
  have hBridge3 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt4 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge8 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge10 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge9.trans hBridge8
  have hInt11 : (612821957914580044621125496374737896143460452840934195388348967063782004910832897604392531084754241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3049073528664427606100124702654983669557313705223263860850748115971923512867566090212823168081279908449915028106527052886801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (982118817145063615133542904955016278685616087544847127083308285314099642578480184641 : Int) * (995499412411433857489 : Int) * (3049073528664427606100124702654983669557313705223263860850748115971923512867566090212823168081279908449915028106527052886801 : Int) = (977698705386123281018563616628183827142888187569048716238415053825599362786861411610747183877795600626449 : Int) * 612821957914580044621125496374737896143460452840934195388348967063782004910832897604392531084754241 * 4975463899890857876894161 := rfl
  have hBridge15 : (q11EdgeS001G022082P01LogP4 * (q11EdgeS001G022082P01LogY ^ 2)) = N3.frac (977698705386123281018563616628183827142888187569048716238415053825599362786861411610747183877795600626449) (3049073528664427606100124702654983669557313705223263860850748115971923512867566090212823168081279908449915028106527052886801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3049073528664427606100124702654983669557313705223263860850748115971923512867566090212823168081279908449915028106527052886801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3049073528664427606100124702654983669557313705223263860850748115971923512867566090212823168081279908449915028106527052886801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (977698705386123281018563616628183827142888187569048716238415053825599362786861411610747183877795600626449 : Int) * 3049073528664427606100124702654983669557313705223263860850748115971923512867566090212823168081279908449915028106527052886801 = (977698705386123281018563616628183827142888187569048716238415053825599362786861411610747183877795600626449 : Int) * 3049073528664427606100124702654983669557313705223263860850748115971923512867566090212823168081279908449915028106527052886801 := rfl
  have hBridge19 : (q11EdgeS001G022082P01LogP4 * (q11EdgeS001G022082P01LogY ^ 2)) = q11EdgeS001G022082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P01LogY ^ 2) 4 q11EdgeS001G022082P01LogP4 q11EdgeS001G022082P01LogP5 q11EdgeS001G022082P01LogP4_exact hBridge19
theorem q11EdgeS001G022082P01LogP6_exact : (q11EdgeS001G022082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P01LogP6 := by
  have hBridge1 : q11EdgeS001G022082P01LogP6 = N3.frac (973298486727305309032504884158727224355935446144335375018842528759466975604809129072847542337250927072201844687601576990126561) (15170555269982692409890342366848215688957403568683474275270180807001766592549752292283708596265013080477845463359486756444087572615134543430990868961) := rfl
  have hBridge2 : q11EdgeS001G022082P01LogP5 = N3.frac (977698705386123281018563616628183827142888187569048716238415053825599362786861411610747183877795600626449) (3049073528664427606100124702654983669557313705223263860850748115971923512867566090212823168081279908449915028106527052886801) := rfl
  have hBridge3 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hInt4 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge8 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge10 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge9.trans hBridge8
  have hInt11 : (3049073528664427606100124702654983669557313705223263860850748115971923512867566090212823168081279908449915028106527052886801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15170555269982692409890342366848215688957403568683474275270180807001766592549752292283708596265013080477845463359486756444087572615134543430990868961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (977698705386123281018563616628183827142888187569048716238415053825599362786861411610747183877795600626449 : Int) * (995499412411433857489 : Int) * (15170555269982692409890342366848215688957403568683474275270180807001766592549752292283708596265013080477845463359486756444087572615134543430990868961 : Int) = (973298486727305309032504884158727224355935446144335375018842528759466975604809129072847542337250927072201844687601576990126561 : Int) * 3049073528664427606100124702654983669557313705223263860850748115971923512867566090212823168081279908449915028106527052886801 * 4975463899890857876894161 := rfl
  have hBridge15 : (q11EdgeS001G022082P01LogP5 * (q11EdgeS001G022082P01LogY ^ 2)) = N3.frac (973298486727305309032504884158727224355935446144335375018842528759466975604809129072847542337250927072201844687601576990126561) (15170555269982692409890342366848215688957403568683474275270180807001766592549752292283708596265013080477845463359486756444087572615134543430990868961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15170555269982692409890342366848215688957403568683474275270180807001766592549752292283708596265013080477845463359486756444087572615134543430990868961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15170555269982692409890342366848215688957403568683474275270180807001766592549752292283708596265013080477845463359486756444087572615134543430990868961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (973298486727305309032504884158727224355935446144335375018842528759466975604809129072847542337250927072201844687601576990126561 : Int) * 15170555269982692409890342366848215688957403568683474275270180807001766592549752292283708596265013080477845463359486756444087572615134543430990868961 = (973298486727305309032504884158727224355935446144335375018842528759466975604809129072847542337250927072201844687601576990126561 : Int) * 15170555269982692409890342366848215688957403568683474275270180807001766592549752292283708596265013080477845463359486756444087572615134543430990868961 := rfl
  have hBridge19 : (q11EdgeS001G022082P01LogP5 * (q11EdgeS001G022082P01LogY ^ 2)) = q11EdgeS001G022082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P01LogY ^ 2) 5 q11EdgeS001G022082P01LogP5 q11EdgeS001G022082P01LogP6 q11EdgeS001G022082P01LogP5_exact hBridge19
def q11EdgeS001G022082P01LogPositive : QI := ⟨((1555354082909 : Rat) / 1099511627776), ((1555354082911 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082P01LogPositive_exact : logPos q11EdgeS001G022082P01LogArgument q11EdgeS001G022082P01LogK = q11EdgeS001G022082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082P01LogArgument q11EdgeS001G022082P01LogK q11EdgeS001G022082P01LogDown q11EdgeS001G022082P01LogUp q11EdgeS001G022082P01LogY q11EdgeS001G022082P01LogH0 q11EdgeS001G022082P01LogP6 q11EdgeS001G022082P01LogPositive
    q11EdgeS001G022082P01LogDown_exact q11EdgeS001G022082P01LogUp_exact q11EdgeS001G022082P01LogY_exact q11EdgeS001G022082P01LogH0_exact q11EdgeS001G022082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P01LogDown = N3.frac (1131063163593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082P01LogUp = N3.frac (565531581797) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G022082P01LogY = N3.frac (31551535817) (2230574791369) := rfl
  have hBridge7 : q11EdgeS001G022082P01LogH0 = N3.frac (10565744485227105773692214890836532798249451152446982620245486262586854876305128919359483133778501295337419808850991736407798828) (10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465) := rfl
  have hBridge8 : q11EdgeS001G022082P01LogP6 = N3.frac (973298486727305309032504884158727224355935446144335375018842528759466975604809129072847542337250927072201844687601576990126561) (15170555269982692409890342366848215688957403568683474275270180807001766592549752292283708596265013080477845463359486756444087572615134543430990868961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1131063163593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131063163592 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2230574791369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2230574791368 rfl
  have hInt15 : (0 : Int) * 2230574791369 ≤ (31551535817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31551535817 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G022082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31551535817 : Int) * (10565744485227105773692214890836532798249451152446982620245486262586854876305128919359483133778501295337419808850991736407798828 : Int) * (23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585 : Int) = (333365465558913255197897414462289609676062792937022899336251969146590618703122379719973236794019786164419496199327359387241687639772622476 : Int) * 2230574791369 * 10565039776822241655136932094699518415016091988598609277847842221842714972086116502587432277401634882778955572389116238252765465 := rfl
  have hBridge21 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogH0) = N3.frac (333365465558913255197897414462289609676062792937022899336251969146590618703122379719973236794019786164419496199327359387241687639772622476) (23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (333365465558913255197897414462289609676062792937022899336251969146590618703122379719973236794019786164419496199327359387241687639772622476 : Int) * (23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585 : Int) = (666730931117826510395794828924579219352125585874045798672503938293181237406244759439946473588039572328838992398654718774483375279545244952 : Int) * 1 * 23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogH0)) = N3.frac (666730931117826510395794828924579219352125585874045798672503938293181237406244759439946473588039572328838992398654718774483375279545244952) (23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15170555269982692409890342366848215688957403568683474275270180807001766592549752292283708596265013080477845463359486756444087572615134543430990868961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33839058156293527590432050257100440372486073062344076693558862029684873571591097749113362810671423404620926151259710305602189153599569371945447526981626592797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31551535817 : Int) * (973298486727305309032504884158727224355935446144335375018842528759466975604809129072847542337250927072201844687601576990126561 : Int) * (33839058156293527590432050257100440372486073062344076693558862029684873571591097749113362810671423404620926151259710305602189153599569371945447526981626592797609 : Int) = (30709062064608472569833331469761517932399291985562872136567137096037174858623800473390525234234196518835031447714332332229661244754535337 : Int) * 2230574791369 * 15170555269982692409890342366848215688957403568683474275270180807001766592549752292283708596265013080477845463359486756444087572615134543430990868961 := rfl
  have hBridge31 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogP6) = N3.frac (30709062064608472569833331469761517932399291985562872136567137096037174858623800473390525234234196518835031447714332332229661244754535337) (33839058156293527590432050257100440372486073062344076693558862029684873571591097749113362810671423404620926151259710305602189153599569371945447526981626592797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2230574791369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (31551535817 : Int) * (31551535817 : Int) * (4975463899890857876894161 : Int) = (995499412411433857489 : Int) * 2230574791369 * 2230574791369 := rfl
  have hBridge36 : (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) = N3.frac (995499412411433857489) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G022082P01LogY ^ 2) = (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogY) := pow_two q11EdgeS001G022082P01LogY
  have hBridge38 : (q11EdgeS001G022082P01LogY ^ 2) = N3.frac (995499412411433857489) (4975463899890857876894161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4975463899890857876894161 - (995499412411433857489 : Int) * 1) * (4975463899890857876894161 : Int) = (4974468400478446443036672 : Int) * 1 * 4975463899890857876894161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G022082P01LogY ^ 2)) = N3.frac (4974468400478446443036672) (4975463899890857876894161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33839058156293527590432050257100440372486073062344076693558862029684873571591097749113362810671423404620926151259710305602189153599569371945447526981626592797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4975463899890857876894161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33832287579079232959489488404673704994500883520496967836116191057027727970261437145526509274301937053049225077669807270060180614635613725572622192937114814906368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4974468400478446443036672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (30709062064608472569833331469761517932399291985562872136567137096037174858623800473390525234234196518835031447714332332229661244754535337 : Int) * 4975463899890857876894161 * (33832287579079232959489488404673704994500883520496967836116191057027727970261437145526509274301937053049225077669807270060180614635613725572622192937114814906368 : Int) = (30709062064608472569833331469761517932399291985562872136567137096037174858623800473390525234234196518835031447714332332229661244754535337 : Int) * 33839058156293527590432050257100440372486073062344076693558862029684873571591097749113362810671423404620926151259710305602189153599569371945447526981626592797609 * (4974468400478446443036672 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogP6) / ((1 : Rat) - (q11EdgeS001G022082P01LogY ^ 2))) = N3.frac (30709062064608472569833331469761517932399291985562872136567137096037174858623800473390525234234196518835031447714332332229661244754535337) (33832287579079232959489488404673704994500883520496967836116191057027727970261437145526509274301937053049225077669807270060180614635613725572622192937114814906368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33832287579079232959489488404673704994500883520496967836116191057027727970261437145526509274301937053049225077669807270060180614635613725572622192937114814906368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16916143789539616479744744202336852497250441760248483918058095528513863985130718572763254637150968526524612538834903635030090307317806862786311096468557407453184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (30709062064608472569833331469761517932399291985562872136567137096037174858623800473390525234234196518835031447714332332229661244754535337 : Int) * (16916143789539616479744744202336852497250441760248483918058095528513863985130718572763254637150968526524612538834903635030090307317806862786311096468557407453184 : Int) = (30709062064608472569833331469761517932399291985562872136567137096037174858623800473390525234234196518835031447714332332229661244754535337 : Int) * 1 * 33832287579079232959489488404673704994500883520496967836116191057027727970261437145526509274301937053049225077669807270060180614635613725572622192937114814906368 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogP6) / ((1 : Rat) - (q11EdgeS001G022082P01LogY ^ 2)))) = N3.frac (30709062064608472569833331469761517932399291985562872136567137096037174858623800473390525234234196518835031447714332332229661244754535337) (16916143789539616479744744202336852497250441760248483918058095528513863985130718572763254637150968526524612538834903635030090307317806862786311096468557407453184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G022082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G022082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G022082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G022082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((565531581797 : Int) * 1099511627776 - (1131063163593 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G022082P01LogUp - q11EdgeS001G022082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1131063163593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1131063163593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1131063163593 : Int) = (1 : Int) * 1099511627776 * (1131063163593 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G022082P01LogUp - q11EdgeS001G022082P01LogDown) / q11EdgeS001G022082P01LogDown) = N3.frac (1) (1131063163593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16916143789539616479744744202336852497250441760248483918058095528513863985130718572763254637150968526524612538834903635030090307317806862786311096468557407453184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((666730931117826510395794828924579219352125585874045798672503938293181237406244759439946473588039572328838992398654718774483375279545244952 : Int) * 16916143789539616479744744202336852497250441760248483918058095528513863985130718572763254637150968526524612538834903635030090307317806862786311096468557407453184 - (30709062064608472569833331469761517932399291985562872136567137096037174858623800473390525234234196518835031447714332332229661244754535337 : Int) * 23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585) * (1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320 : Int) = (50251999219199995380330189697947591895377292204725836038070767737888586196289973134181572521408516329982061785431358901544883660569192166256842010464749091348399 : Int) * 23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585 * 16916143789539616479744744202336852497250441760248483918058095528513863985130718572763254637150968526524612538834903635030090307317806862786311096468557407453184 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogP6) / ((1 : Rat) - (q11EdgeS001G022082P01LogY ^ 2))))) = N3.frac (50251999219199995380330189697947591895377292204725836038070767737888586196289973134181572521408516329982061785431358901544883660569192166256842010464749091348399) (1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G022082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (169391164579549763715095342754876090260629309160813408984766009377856799930450959218992398920140428093441421182409752052131603457295391139274851334495404032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((50251999219199995380330189697947591895377292204725836038070767737888586196289973134181572521408516329982061785431358901544883660569192166256842010464749091348399 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320) * (169391164579549763715095342754876090260629309160813408984766009377856799930450959218992398920140428093441421182409752052131603457295391139274851334495404032000000000000000000000 : Int) = (239618420380502981338007201995108144279177093624575666131266194558233933963936368033490999284299053426980920821759582680137042853827815364663309009967233248339729297763375848063 : Int) * 1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogP6) / ((1 : Rat) - (q11EdgeS001G022082P01LogY ^ 2))))) + ((q11EdgeS001G022082P01LogK : Rat) * L2.lo)) = N3.frac (239618420380502981338007201995108144279177093624575666131266194558233933963936368033490999284299053426980920821759582680137042853827815364663309009967233248339729297763375848063) (169391164579549763715095342754876090260629309160813408984766009377856799930450959218992398920140428093441421182409752052131603457295391139274851334495404032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16916143789539616479744744202336852497250441760248483918058095528513863985130718572763254637150968526524612538834903635030090307317806862786311096468557407453184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((666730931117826510395794828924579219352125585874045798672503938293181237406244759439946473588039572328838992398654718774483375279545244952 : Int) * 16916143789539616479744744202336852497250441760248483918058095528513863985130718572763254637150968526524612538834903635030090307317806862786311096468557407453184 + (30709062064608472569833331469761517932399291985562872136567137096037174858623800473390525234234196518835031447714332332229661244754535337 : Int) * 23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585) * (1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320 : Int) = (50251999219199995380336638600981159674616957204334485956836571589205554399438652232971740328128827328081473795730548082813839017173212176046610239326147543769169 : Int) * 23566111395990458001705963554261098439319292944246055216618998417313643363593521976460389700846568262074181596825572930026952424179663271585 * 16916143789539616479744744202336852497250441760248483918058095528513863985130718572763254637150968526524612538834903635030090307317806862786311096468557407453184 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogP6) / ((1 : Rat) - (q11EdgeS001G022082P01LogY ^ 2))))) = N3.frac (50251999219199995380336638600981159674616957204334485956836571589205554399438652232971740328128827328081473795730548082813839017173212176046610239326147543769169) (1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1131063163593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((50251999219199995380336638600981159674616957204334485956836571589205554399438652232971740328128827328081473795730548082813839017173212176046610239326147543769169 : Int) * 1131063163593 + (1 : Int) * 1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320) * (1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320 : Int) = (50251999220770371956176396915964158957797087558633257408141382000374738110773639612113428398743784408976329308158225826667700147272468915892809680854389053923409 : Int) * 1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320 * 1131063163593 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogP6) / ((1 : Rat) - (q11EdgeS001G022082P01LogY ^ 2))))) + ((q11EdgeS001G022082P01LogUp - q11EdgeS001G022082P01LogDown) / q11EdgeS001G022082P01LogDown)) = N3.frac (50251999220770371956176396915964158957797087558633257408141382000374738110773639612113428398743784408976329308158225826667700147272468915892809680854389053923409) (1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G022082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (169391164579549763715095342754876090260629309160813408984766009377856799930450959218992398920140428093441421182409752052131603457295391139274851334495404032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((50251999220770371956176396915964158957797087558633257408141382000374738110773639612113428398743784408976329308158225826667700147272468915892809680854389053923409 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320) * (169391164579549763715095342754876090260629309160813408984766009377856799930450959218992398920140428093441421182409752052131603457295391139274851334495404032000000000000000000000 : Int) = (239618420380652744119093036251644617221831340110895986298282529762562312024971130085923991009668766159226800090074761581398657187920776343456671306541480551707356949956292437377 : Int) * 1776195097901659730373198141245369512211296384826090811396100030493955718438725450140141736900851695285084316577664881678159482268369720592562665129198527782584320 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogP6) / ((1 : Rat) - (q11EdgeS001G022082P01LogY ^ 2))))) + ((q11EdgeS001G022082P01LogUp - q11EdgeS001G022082P01LogDown) / q11EdgeS001G022082P01LogDown)) + ((q11EdgeS001G022082P01LogK : Rat) * L2.hi)) = N3.frac (239618420380652744119093036251644617221831340110895986298282529762562312024971130085923991009668766159226800090074761581398657187920776343456671306541480551707356949956292437377) (169391164579549763715095342754876090260629309160813408984766009377856799930450959218992398920140428093441421182409752052131603457295391139274851334495404032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (169391164579549763715095342754876090260629309160813408984766009377856799930450959218992398920140428093441421182409752052131603457295391139274851334495404032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1555354082909 : Int) * 169391164579549763715095342754876090260629309160813408984766009377856799930450959218992398920140428093441421182409752052131603457295391139274851334495404032000000000000000000000 ≤ (239618420380502981338007201995108144279177093624575666131266194558233933963936368033490999284299053426980920821759582680137042853827815364663309009967233248339729297763375848063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167578985353487531645271550300062453906770373297328798832749248731721438133819189447605765906542409147724007462705877069962873087656831080145702838302920547006774780633586597888 rfl
  have hInt114 : (239618420380502981338007201995108144279177093624575666131266194558233933963936368033490999284299053426980920821759582680137042853827815364663309009967233248339729297763375848063 : Int) * 1099511627776 < ((1555354082909 : Int)+1) * 169391164579549763715095342754876090260629309160813408984766009377856799930450959218992398920140428093441421182409752052131603457295391139274851334495404032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1812179226062232069823792454813636353858935863484610152016760646135361796631769771386633013598018945717413719703874982168730369638560059129148496192483484993225219366413402111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogP6) / ((1 : Rat) - (q11EdgeS001G022082P01LogY ^ 2))))) + ((q11EdgeS001G022082P01LogK : Rat) * L2.lo))) = N3.frac (1555354082909) 1099511627776 := root129_rdn_cert (1555354082909 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (169391164579549763715095342754876090260629309160813408984766009377856799930450959218992398920140428093441421182409752052131603457295391139274851334495404032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1555354082911 : Int)-1) * 169391164579549763715095342754876090260629309160813408984766009377856799930450959218992398920140428093441421182409752052131603457295391139274851334495404032000000000000000000000 < (239618420380652744119093036251644617221831340110895986298282529762562312024971130085923991009668766159226800090074761581398657187920776343456671306541480551707356949956292437377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162853739985884136109536340636737619778924807518126295541131762072122541394801623355404968627581139627876801015104881521917087927101434991327172471526282921109669874263813783551 rfl
  have hInt118 : (239618420380652744119093036251644617221831340110895986298282529762562312024971130085923991009668766159226800090074761581398657187920776343456671306541480551707356949956292437377 : Int) * 1099511627776 ≤ (1555354082911 : Int) * 169391164579549763715095342754876090260629309160813408984766009377856799930450959218992398920140428093441421182409752052131603457295391139274851334495404032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6537424593665627605559002118138470481704501642687113443634247305734258535649335863587430292559288465564620167304870530214515530193956147947678862969121110890330125736186216448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogP6) / ((1 : Rat) - (q11EdgeS001G022082P01LogY ^ 2))))) + ((q11EdgeS001G022082P01LogUp - q11EdgeS001G022082P01LogDown) / q11EdgeS001G022082P01LogDown)) + ((q11EdgeS001G022082P01LogK : Rat) * L2.hi))) = N3.frac (1555354082911) 1099511627776 := root129_rup_cert (1555354082911 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G022082P01LogPositive.lo = N3.frac (1555354082909) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G022082P01LogPositive.hi = N3.frac (1555354082911) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1555354082909 : Int) * 1099511627776 = (1555354082909 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogP6) / ((1 : Rat) - (q11EdgeS001G022082P01LogY ^ 2))))) + ((q11EdgeS001G022082P01LogK : Rat) * L2.lo))) = q11EdgeS001G022082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1555354082911 : Int) * 1099511627776 = (1555354082911 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P01LogY * q11EdgeS001G022082P01LogP6) / ((1 : Rat) - (q11EdgeS001G022082P01LogY ^ 2))))) + ((q11EdgeS001G022082P01LogUp - q11EdgeS001G022082P01LogDown) / q11EdgeS001G022082P01LogDown)) + ((q11EdgeS001G022082P01LogK : Rat) * L2.hi))) = q11EdgeS001G022082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G022082P01LogValue : QI := ⟨((1555354082909 : Rat) / 1099511627776), ((1555354082911 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082P01LogValue_exact : logI q11EdgeS001G022082P01LogArgument = q11EdgeS001G022082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082P01LogArgument q11EdgeS001G022082P01LogK q11EdgeS001G022082P01LogPositive q11EdgeS001G022082P01LogValue q11EdgeS001G022082P01LogK_exact q11EdgeS001G022082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P01LogArgument = N3.frac (100921526545751160433815754531946968063409) (24526568343323132075464848599173506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24526568343323132075464848599173506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24526568343323132075464848599173506249999 rfl
  have hInt7 : (0 : Int) * 24526568343323132075464848599173506250000 < (100921526545751160433815754531946968063409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100921526545751160433815754531946968063408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P01LogPositive.lo = N3.frac (1555354082909) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G022082P01LogPositive.hi = N3.frac (1555354082911) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G022082P01LogValue.lo = N3.frac (1555354082909) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G022082P01LogValue.hi = N3.frac (1555354082911) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1555354082909 : Int) * 1099511627776 = (1555354082909 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G022082P01LogPositive.lo = q11EdgeS001G022082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1555354082911 : Int) * 1099511627776 = (1555354082911 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G022082P01LogPositive.hi = q11EdgeS001G022082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082P01AtanMagnitude : Rat := ((317217385512574808903 : Rat) / 17165572356250000000)
def q11EdgeS001G022082P01AtanReduced : Rat := ((17165572356250000000 : Rat) / 317217385512574808903)
def q11EdgeS001G022082P01AtanRatio : Rat := ((17165572356250000000 : Rat) / 317217385512574808903)
def q11EdgeS001G022082P01AtanDown : Rat := ((29748915515 : Rat) / 549755813888)
def q11EdgeS001G022082P01AtanUp : Rat := ((59497831031 : Rat) / 1099511627776)
def q11EdgeS001G022082P01AtanIndex : Nat := 0
theorem q11EdgeS001G022082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082P01AtanArgument = q11EdgeS001G022082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082P01AtanArgument = N3.frac (317217385512574808903) (17165572356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17165572356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17165572356249999999 rfl
  have hInt5 : (0 : Int) * 17165572356250000000 ≤ (317217385512574808903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317217385512574808903 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082P01AtanMagnitude = N3.frac (317217385512574808903) (17165572356250000000) := rfl
  have hInt8 : (17165572356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17165572356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317217385512574808903 : Int) * 17165572356250000000 = (317217385512574808903 : Int) * 17165572356250000000 := rfl
  have hBridge11 : q11EdgeS001G022082P01AtanArgument = q11EdgeS001G022082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082P01AtanMagnitude = q11EdgeS001G022082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G022082P01AtanMagnitude = N3.frac (317217385512574808903) (17165572356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17165572356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17165572356249999999 rfl
  have hInt5 : (1 : Int) * 17165572356250000000 < (317217385512574808903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300051813156324808902 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17165572356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (317217385512574808903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317217385512574808903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 17165572356250000000 * (317217385512574808903 : Int) = (17165572356250000000 : Int) * 1 * (317217385512574808903 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082P01AtanMagnitude) = N3.frac (17165572356250000000) (317217385512574808903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082P01AtanReduced = N3.frac (17165572356250000000) (317217385512574808903) := rfl
  have hInt14 : (317217385512574808903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317217385512574808903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17165572356250000000 : Int) * 317217385512574808903 = (17165572356250000000 : Int) * 317217385512574808903 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082P01AtanMagnitude) = q11EdgeS001G022082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082P01AtanIndex_exact : atIdx q11EdgeS001G022082P01AtanReduced = q11EdgeS001G022082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G022082P01AtanReduced = N3.frac (17165572356250000000) (317217385512574808903) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (317217385512574808903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317217385512574808902 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (17165572356250000000 : Int) * 8 < (1 : Int) * 317217385512574808903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179892806662574808902 rfl
  have hBridge13 : q11EdgeS001G022082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082P01AtanIndex]
theorem q11EdgeS001G022082P01AtanRatio_exact : (q11EdgeS001G022082P01AtanReduced - (q11EdgeS001G022082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082P01AtanReduced * ((q11EdgeS001G022082P01AtanIndex : Rat) / 4)) = q11EdgeS001G022082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G022082P01AtanReduced = N3.frac (17165572356250000000) (317217385512574808903) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (317217385512574808903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317217385512574808903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((17165572356250000000 : Int) * 1 - (0 : Int) * 317217385512574808903) * (317217385512574808903 : Int) = (17165572356250000000 : Int) * 317217385512574808903 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082P01AtanReduced - ((q11EdgeS001G022082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (17165572356250000000) (317217385512574808903) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (317217385512574808903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17165572356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317217385512574808903 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082P01AtanReduced * ((q11EdgeS001G022082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082P01AtanReduced * ((q11EdgeS001G022082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (317217385512574808903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317217385512574808903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17165572356250000000 : Int) * 1 * (317217385512574808903 : Int) = (17165572356250000000 : Int) * 317217385512574808903 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P01AtanReduced - ((q11EdgeS001G022082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P01AtanReduced * ((q11EdgeS001G022082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (17165572356250000000) (317217385512574808903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082P01AtanRatio = N3.frac (17165572356250000000) (317217385512574808903) := rfl
  have hInt35 : (317217385512574808903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (317217385512574808903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (17165572356250000000 : Int) * 317217385512574808903 = (17165572356250000000 : Int) * 317217385512574808903 := rfl
  have hBridge38 : ((q11EdgeS001G022082P01AtanReduced - ((q11EdgeS001G022082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P01AtanReduced * ((q11EdgeS001G022082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082P01AtanDown_exact : rdn q11EdgeS001G022082P01AtanRatio = q11EdgeS001G022082P01AtanDown := by
  have hBridge1 : q11EdgeS001G022082P01AtanRatio = N3.frac (17165572356250000000) (317217385512574808903) := rfl
  have hInt2 : 0 < (317217385512574808903 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59497831030 : Int) * 317217385512574808903 ≤ (17165572356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121599346854766339910 rfl
  have hInt4 : (17165572356250000000 : Int) * 1099511627776 < ((59497831030 : Int)+1) * 317217385512574808903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195618038657808468992 rfl
  have hBridge5 : (rdn q11EdgeS001G022082P01AtanRatio) = N3.frac (59497831030) 1099511627776 := root129_rdn_cert (59497831030 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59497831030 : Int) * 549755813888 = (29748915515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082P01AtanRatio) = q11EdgeS001G022082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082P01AtanUp_exact : rup q11EdgeS001G022082P01AtanRatio = q11EdgeS001G022082P01AtanUp := by
  have hBridge1 : q11EdgeS001G022082P01AtanRatio = N3.frac (17165572356250000000) (317217385512574808903) := rfl
  have hInt2 : 0 < (317217385512574808903 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59497831031 : Int)-1) * 317217385512574808903 < (17165572356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121599346854766339909 rfl
  have hInt4 : (17165572356250000000 : Int) * 1099511627776 ≤ (59497831031 : Int) * 317217385512574808903 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195618038657808468993 rfl
  have hBridge5 : (rup q11EdgeS001G022082P01AtanRatio) = N3.frac (59497831031) 1099511627776 := root129_rup_cert (59497831031 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P01AtanUp = N3.frac (59497831031) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59497831031 : Int) * 1099511627776 = (59497831031 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082P01AtanRatio) = q11EdgeS001G022082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082P01AtanH0 : Rat := ((158714093559684837080006914621498895421198939359747365507452572596149683832133900076786552517532426550907841993629229387 : Rat) / (63 * 2 ^ 390))
def q11EdgeS001G022082P01AtanH1 : Rat := ((174910484170187799968695744463885024911650846847161453409198317918037841148858825582169776389501 : Rat) / (63 * 2 ^ 312))
def q11EdgeS001G022082P01AtanH2 : Rat := ((1735610583944452302422479144897362368114677933493984134728032814338404967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS001G022082P01AtanH3 : Rat := ((820226837143724132036573869754124605285262636749 : Rat) / (63 * 2 ^ 156))
def q11EdgeS001G022082P01AtanH4 : Rat := ((301507365651942069182269 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G022082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P01AtanP1 : Rat := ((884997974318607715225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G022082P01AtanP2 : Rat := ((783221414548039041051298784500894696800625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G022082P01AtanP3 : Rat := ((693149365317969062407745549225408695604547108249716248602015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G022082P01AtanP4 : Rat := ((613435784206631221619151351582971211713877129011969820367987003162990048611000390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G022082P01AtanP5 : Rat := ((542889426397415202141424858564519652498427471641638061275698698401675792613151967483696113008613759765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G022082P01AtanP6 : Rat := ((480456042640703332496252721702797342257552730320927077915396986199369025780747940572852218689992132944988670587172812744140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G022082P01AtanH6_exact : hsum (-q11EdgeS001G022082P01AtanDown ^ 2) 6 0 = q11EdgeS001G022082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29748915515 : Int) * (29748915515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01AtanDown ^ 2) = (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) := pow_two q11EdgeS001G022082P01AtanDown
  have hBridge8 : (q11EdgeS001G022082P01AtanDown ^ 2) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P01AtanDown ^ 2)) = N3.frac (-884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082P01AtanH5_exact : hsum (-q11EdgeS001G022082P01AtanDown ^ 2) 5 1 = q11EdgeS001G022082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29748915515 : Int) * (29748915515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01AtanDown ^ 2) = (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) := pow_two q11EdgeS001G022082P01AtanDown
  have hBridge8 : (q11EdgeS001G022082P01AtanDown ^ 2) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P01AtanDown ^ 2)) = N3.frac (-884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-884997974318607715225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH6)) = q11EdgeS001G022082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P01AtanDown ^ 2) 5 0 q11EdgeS001G022082P01AtanH6 q11EdgeS001G022082P01AtanH5 q11EdgeS001G022082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_21c953d22c2ccf91 : q11EdgeS001G022082P01AtanH4 = N3.frac (301507365651942069182269) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanH4_exact : hsum (-q11EdgeS001G022082P01AtanDown ^ 2) 4 2 = q11EdgeS001G022082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29748915515 : Int) * (29748915515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01AtanDown ^ 2) = (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) := pow_two q11EdgeS001G022082P01AtanDown
  have hBridge8 : (q11EdgeS001G022082P01AtanDown ^ 2) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P01AtanDown ^ 2)) = N3.frac (-884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P01AtanH4 = N3.frac (301507365651942069182269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_21c953d22c2ccf91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-884997974318607715225 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-80454361301691610475 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH5) = N3.frac (-80454361301691610475) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-80454361301691610475 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301507365651942069182269 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH5)) = N3.frac (301507365651942069182269) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301507365651942069182269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301507365651942069182269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH5)) = q11EdgeS001G022082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P01AtanDown ^ 2) 4 1 q11EdgeS001G022082P01AtanH5 q11EdgeS001G022082P01AtanH4 q11EdgeS001G022082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aafe57c10c92e42c : q11EdgeS001G022082P01AtanH3 = N3.frac (820226837143724132036573869754124605285262636749) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanH3_exact : hsum (-q11EdgeS001G022082P01AtanDown ^ 2) 3 3 = q11EdgeS001G022082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29748915515 : Int) * (29748915515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01AtanDown ^ 2) = (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) := pow_two q11EdgeS001G022082P01AtanDown
  have hBridge8 : (q11EdgeS001G022082P01AtanDown ^ 2) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P01AtanDown ^ 2)) = N3.frac (-884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P01AtanH3 = N3.frac (820226837143724132036573869754124605285262636749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aafe57c10c92e42c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P01AtanH4 = N3.frac (301507365651942069182269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_21c953d22c2ccf91
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-884997974318607715225 : Int) * (301507365651942069182269 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-266833407844108493285549806969227610171345525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH4) = N3.frac (-266833407844108493285549806969227610171345525) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-266833407844108493285549806969227610171345525 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (820226837143724132036573869754124605285262636749 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH4)) = N3.frac (820226837143724132036573869754124605285262636749) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (820226837143724132036573869754124605285262636749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (820226837143724132036573869754124605285262636749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH4)) = q11EdgeS001G022082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P01AtanDown ^ 2) 3 2 q11EdgeS001G022082P01AtanH4 q11EdgeS001G022082P01AtanH3 q11EdgeS001G022082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8d47e52e5151587d : q11EdgeS001G022082P01AtanH2 = N3.frac (1735610583944452302422479144897362368114677933493984134728032814338404967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanH2_exact : hsum (-q11EdgeS001G022082P01AtanDown ^ 2) 2 4 = q11EdgeS001G022082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29748915515 : Int) * (29748915515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01AtanDown ^ 2) = (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) := pow_two q11EdgeS001G022082P01AtanDown
  have hBridge8 : (q11EdgeS001G022082P01AtanDown ^ 2) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P01AtanDown ^ 2)) = N3.frac (-884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P01AtanH2 = N3.frac (1735610583944452302422479144897362368114677933493984134728032814338404967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8d47e52e5151587d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P01AtanH3 = N3.frac (820226837143724132036573869754124605285262636749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aafe57c10c92e42c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-884997974318607715225 : Int) * (820226837143724132036573869754124605285262636749 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-725899089353954402215866479289609180600305498590655434584658011803525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH3) = N3.frac (-725899089353954402215866479289609180600305498590655434584658011803525) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-725899089353954402215866479289609180600305498590655434584658011803525 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1735610583944452302422479144897362368114677933493984134728032814338404967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH3)) = N3.frac (1735610583944452302422479144897362368114677933493984134728032814338404967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1735610583944452302422479144897362368114677933493984134728032814338404967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1735610583944452302422479144897362368114677933493984134728032814338404967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH3)) = q11EdgeS001G022082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P01AtanDown ^ 2) 2 3 q11EdgeS001G022082P01AtanH3 q11EdgeS001G022082P01AtanH2 q11EdgeS001G022082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4ae50be0b26f3386 : q11EdgeS001G022082P01AtanH1 = N3.frac (174910484170187799968695744463885024911650846847161453409198317918037841148858825582169776389501) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanH1_exact : hsum (-q11EdgeS001G022082P01AtanDown ^ 2) 1 5 = q11EdgeS001G022082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29748915515 : Int) * (29748915515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01AtanDown ^ 2) = (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) := pow_two q11EdgeS001G022082P01AtanDown
  have hBridge8 : (q11EdgeS001G022082P01AtanDown ^ 2) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P01AtanDown ^ 2)) = N3.frac (-884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P01AtanH1 = N3.frac (174910484170187799968695744463885024911650846847161453409198317918037841148858825582169776389501) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4ae50be0b26f3386
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P01AtanH2 = N3.frac (1735610583944452302422479144897362368114677933493984134728032814338404967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8d47e52e5151587d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-884997974318607715225 : Int) * (1735610583944452302422479144897362368114677933493984134728032814338404967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-307202370199355227770879870336046989352258502407719125519938973628620731584344536901332304515 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH2) = N3.frac (-307202370199355227770879870336046989352258502407719125519938973628620731584344536901332304515) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-307202370199355227770879870336046989352258502407719125519938973628620731584344536901332304515 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (174910484170187799968695744463885024911650846847161453409198317918037841148858825582169776389501 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH2)) = N3.frac (174910484170187799968695744463885024911650846847161453409198317918037841148858825582169776389501) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (174910484170187799968695744463885024911650846847161453409198317918037841148858825582169776389501 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (174910484170187799968695744463885024911650846847161453409198317918037841148858825582169776389501 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH2)) = q11EdgeS001G022082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P01AtanDown ^ 2) 1 4 q11EdgeS001G022082P01AtanH2 q11EdgeS001G022082P01AtanH1 q11EdgeS001G022082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6aa7a100e8206e40 : q11EdgeS001G022082P01AtanH0 = N3.frac (158714093559684837080006914621498895421198939359747365507452572596149683832133900076786552517532426550907841993629229387) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanH0_exact : hsum (-q11EdgeS001G022082P01AtanDown ^ 2) 0 6 = q11EdgeS001G022082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29748915515 : Int) * (29748915515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P01AtanDown ^ 2) = (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) := pow_two q11EdgeS001G022082P01AtanDown
  have hBridge8 : (q11EdgeS001G022082P01AtanDown ^ 2) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P01AtanDown ^ 2)) = N3.frac (-884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P01AtanH0 = N3.frac (158714093559684837080006914621498895421198939359747365507452572596149683832133900076786552517532426550907841993629229387) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6aa7a100e8206e40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P01AtanH1 = N3.frac (174910484170187799968695744463885024911650846847161453409198317918037841148858825582169776389501) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4ae50be0b26f3386
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-884997974318607715225 : Int) * (174910484170187799968695744463885024911650846847161453409198317918037841148858825582169776389501 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-154795424177703103902175062280155440882569378769315457714946409769066350542853108435769022163553312824482063287852725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH1) = N3.frac (-154795424177703103902175062280155440882569378769315457714946409769066350542853108435769022163553312824482063287852725) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-154795424177703103902175062280155440882569378769315457714946409769066350542853108435769022163553312824482063287852725 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158714093559684837080006914621498895421198939359747365507452572596149683832133900076786552517532426550907841993629229387 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH1)) = N3.frac (158714093559684837080006914621498895421198939359747365507452572596149683832133900076786552517532426550907841993629229387) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158714093559684837080006914621498895421198939359747365507452572596149683832133900076786552517532426550907841993629229387 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158714093559684837080006914621498895421198939359747365507452572596149683832133900076786552517532426550907841993629229387 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P01AtanDown ^ 2)) * q11EdgeS001G022082P01AtanH1)) = q11EdgeS001G022082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P01AtanDown ^ 2) 0 5 q11EdgeS001G022082P01AtanH1 q11EdgeS001G022082P01AtanH0 q11EdgeS001G022082P01AtanH1_exact hBridge33
theorem q11EdgeS001G022082P01AtanP0_exact : (q11EdgeS001G022082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G022082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_76c8eb444aba8cac : q11EdgeS001G022082P01AtanP1 = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanP1_exact : (q11EdgeS001G022082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G022082P01AtanP1 = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_76c8eb444aba8cac
  have hBridge2 : q11EdgeS001G022082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29748915515 : Int) * (29748915515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P01AtanDown ^ 2) = (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) := pow_two q11EdgeS001G022082P01AtanDown
  have hBridge10 : (q11EdgeS001G022082P01AtanDown ^ 2) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (884997974318607715225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P01AtanP0 * (q11EdgeS001G022082P01AtanDown ^ 2)) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (884997974318607715225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (884997974318607715225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P01AtanP0 * (q11EdgeS001G022082P01AtanDown ^ 2)) = q11EdgeS001G022082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P01AtanDown ^ 2) 0 q11EdgeS001G022082P01AtanP0 q11EdgeS001G022082P01AtanP1 q11EdgeS001G022082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d3e2df156a0db539 : q11EdgeS001G022082P01AtanP2 = N3.frac (783221414548039041051298784500894696800625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanP2_exact : (q11EdgeS001G022082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G022082P01AtanP2 = N3.frac (783221414548039041051298784500894696800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3e2df156a0db539
  have hBridge2 : q11EdgeS001G022082P01AtanP1 = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_76c8eb444aba8cac
  have hBridge3 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29748915515 : Int) * (29748915515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P01AtanDown ^ 2) = (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) := pow_two q11EdgeS001G022082P01AtanDown
  have hBridge10 : (q11EdgeS001G022082P01AtanDown ^ 2) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (884997974318607715225 : Int) * (884997974318607715225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (783221414548039041051298784500894696800625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P01AtanP1 * (q11EdgeS001G022082P01AtanDown ^ 2)) = N3.frac (783221414548039041051298784500894696800625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (783221414548039041051298784500894696800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (783221414548039041051298784500894696800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P01AtanP1 * (q11EdgeS001G022082P01AtanDown ^ 2)) = q11EdgeS001G022082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P01AtanDown ^ 2) 1 q11EdgeS001G022082P01AtanP1 q11EdgeS001G022082P01AtanP2 q11EdgeS001G022082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bd8a88803f87b01d : q11EdgeS001G022082P01AtanP3 = N3.frac (693149365317969062407745549225408695604547108249716248602015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanP3_exact : (q11EdgeS001G022082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G022082P01AtanP3 = N3.frac (693149365317969062407745549225408695604547108249716248602015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd8a88803f87b01d
  have hBridge2 : q11EdgeS001G022082P01AtanP2 = N3.frac (783221414548039041051298784500894696800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3e2df156a0db539
  have hBridge3 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29748915515 : Int) * (29748915515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P01AtanDown ^ 2) = (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) := pow_two q11EdgeS001G022082P01AtanDown
  have hBridge10 : (q11EdgeS001G022082P01AtanDown ^ 2) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (783221414548039041051298784500894696800625 : Int) * (884997974318607715225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (693149365317969062407745549225408695604547108249716248602015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P01AtanP2 * (q11EdgeS001G022082P01AtanDown ^ 2)) = N3.frac (693149365317969062407745549225408695604547108249716248602015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (693149365317969062407745549225408695604547108249716248602015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (693149365317969062407745549225408695604547108249716248602015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P01AtanP2 * (q11EdgeS001G022082P01AtanDown ^ 2)) = q11EdgeS001G022082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P01AtanDown ^ 2) 2 q11EdgeS001G022082P01AtanP2 q11EdgeS001G022082P01AtanP3 q11EdgeS001G022082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_83d76d1e3184ffdf : q11EdgeS001G022082P01AtanP4 = N3.frac (613435784206631221619151351582971211713877129011969820367987003162990048611000390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanP4_exact : (q11EdgeS001G022082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G022082P01AtanP4 = N3.frac (613435784206631221619151351582971211713877129011969820367987003162990048611000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_83d76d1e3184ffdf
  have hBridge2 : q11EdgeS001G022082P01AtanP3 = N3.frac (693149365317969062407745549225408695604547108249716248602015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd8a88803f87b01d
  have hBridge3 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29748915515 : Int) * (29748915515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P01AtanDown ^ 2) = (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) := pow_two q11EdgeS001G022082P01AtanDown
  have hBridge10 : (q11EdgeS001G022082P01AtanDown ^ 2) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (693149365317969062407745549225408695604547108249716248602015625 : Int) * (884997974318607715225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (613435784206631221619151351582971211713877129011969820367987003162990048611000390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P01AtanP3 * (q11EdgeS001G022082P01AtanDown ^ 2)) = N3.frac (613435784206631221619151351582971211713877129011969820367987003162990048611000390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (613435784206631221619151351582971211713877129011969820367987003162990048611000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (613435784206631221619151351582971211713877129011969820367987003162990048611000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P01AtanP3 * (q11EdgeS001G022082P01AtanDown ^ 2)) = q11EdgeS001G022082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P01AtanDown ^ 2) 3 q11EdgeS001G022082P01AtanP3 q11EdgeS001G022082P01AtanP4 q11EdgeS001G022082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_541faed83fdb18da : q11EdgeS001G022082P01AtanP5 = N3.frac (542889426397415202141424858564519652498427471641638061275698698401675792613151967483696113008613759765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanP5_exact : (q11EdgeS001G022082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G022082P01AtanP5 = N3.frac (542889426397415202141424858564519652498427471641638061275698698401675792613151967483696113008613759765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_541faed83fdb18da
  have hBridge2 : q11EdgeS001G022082P01AtanP4 = N3.frac (613435784206631221619151351582971211713877129011969820367987003162990048611000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_83d76d1e3184ffdf
  have hBridge3 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29748915515 : Int) * (29748915515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P01AtanDown ^ 2) = (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) := pow_two q11EdgeS001G022082P01AtanDown
  have hBridge10 : (q11EdgeS001G022082P01AtanDown ^ 2) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (613435784206631221619151351582971211713877129011969820367987003162990048611000390625 : Int) * (884997974318607715225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (542889426397415202141424858564519652498427471641638061275698698401675792613151967483696113008613759765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P01AtanP4 * (q11EdgeS001G022082P01AtanDown ^ 2)) = N3.frac (542889426397415202141424858564519652498427471641638061275698698401675792613151967483696113008613759765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (542889426397415202141424858564519652498427471641638061275698698401675792613151967483696113008613759765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (542889426397415202141424858564519652498427471641638061275698698401675792613151967483696113008613759765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P01AtanP4 * (q11EdgeS001G022082P01AtanDown ^ 2)) = q11EdgeS001G022082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P01AtanDown ^ 2) 4 q11EdgeS001G022082P01AtanP4 q11EdgeS001G022082P01AtanP5 q11EdgeS001G022082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df063284d59de0af : q11EdgeS001G022082P01AtanP6 = N3.frac (480456042640703332496252721702797342257552730320927077915396986199369025780747940572852218689992132944988670587172812744140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanP6_exact : (q11EdgeS001G022082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G022082P01AtanP6 = N3.frac (480456042640703332496252721702797342257552730320927077915396986199369025780747940572852218689992132944988670587172812744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df063284d59de0af
  have hBridge2 : q11EdgeS001G022082P01AtanP5 = N3.frac (542889426397415202141424858564519652498427471641638061275698698401675792613151967483696113008613759765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_541faed83fdb18da
  have hBridge3 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29748915515 : Int) * (29748915515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (884997974318607715225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P01AtanDown ^ 2) = (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanDown) := pow_two q11EdgeS001G022082P01AtanDown
  have hBridge10 : (q11EdgeS001G022082P01AtanDown ^ 2) = N3.frac (884997974318607715225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (542889426397415202141424858564519652498427471641638061275698698401675792613151967483696113008613759765625 : Int) * (884997974318607715225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (480456042640703332496252721702797342257552730320927077915396986199369025780747940572852218689992132944988670587172812744140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P01AtanP5 * (q11EdgeS001G022082P01AtanDown ^ 2)) = N3.frac (480456042640703332496252721702797342257552730320927077915396986199369025780747940572852218689992132944988670587172812744140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (480456042640703332496252721702797342257552730320927077915396986199369025780747940572852218689992132944988670587172812744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (480456042640703332496252721702797342257552730320927077915396986199369025780747940572852218689992132944988670587172812744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P01AtanP5 * (q11EdgeS001G022082P01AtanDown ^ 2)) = q11EdgeS001G022082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P01AtanDown ^ 2) 5 q11EdgeS001G022082P01AtanP5 q11EdgeS001G022082P01AtanP6 q11EdgeS001G022082P01AtanP5_exact hBridge19
def q11EdgeS001G022082P01AtanSeries : QI := ⟨((18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835 : Rat) / (819 * 2 ^ 507)), ((18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS001G022082P01AtanShifted : QI := ⟨((18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835 : Rat) / (819 * 2 ^ 507)), ((18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS001G022082P01AtanPositive : QI := ⟨((49636575458947077493850629217387222362880513955778405257171572838333247076741423528847849486358223380439696886390850174375043789532915927399261205806504166462049826287611 : Rat) / (78105926513671875 * 2 ^ 507)), ((49636575458976841711523643554452304268783979457566612508510908134034012582878629067601639450078227648675660291062895766234555445397785806055169478362711210073846461059077 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS001G022082P01AtanValue : QI := ⟨((1667668967429 : Rat) / 1099511627776), ((1667668967431 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_77a894e0cf893206 : q11EdgeS001G022082P01AtanSeries.lo = N3.frac (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_791b38e111a3006f : q11EdgeS001G022082P01AtanSeries.hi = N3.frac (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanSeries_exact : atser q11EdgeS001G022082P01AtanRatio = q11EdgeS001G022082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082P01AtanRatio q11EdgeS001G022082P01AtanDown q11EdgeS001G022082P01AtanUp q11EdgeS001G022082P01AtanH0 q11EdgeS001G022082P01AtanP6 q11EdgeS001G022082P01AtanSeries
    q11EdgeS001G022082P01AtanDown_exact q11EdgeS001G022082P01AtanUp_exact q11EdgeS001G022082P01AtanH0_exact q11EdgeS001G022082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P01AtanDown = N3.frac (29748915515) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G022082P01AtanUp = N3.frac (59497831031) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082P01AtanH0 = N3.frac (158714093559684837080006914621498895421198939359747365507452572596149683832133900076786552517532426550907841993629229387) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6aa7a100e8206e40
  have hBridge7 : q11EdgeS001G022082P01AtanP6 = N3.frac (480456042640703332496252721702797342257552730320927077915396986199369025780747940572852218689992132944988670587172812744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df063284d59de0af
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (29748915515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29748915515 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (29748915515 : Int) * (158714093559684837080006914621498895421198939359747365507452572596149683832133900076786552517532426550907841993629229387 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (4721572160346869828319664998690788842551067587020732568225031685032261158616112835551775163532182713735900238019445113268418239305 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanH0) = N3.frac (4721572160346869828319664998690788842551067587020732568225031685032261158616112835551775163532182713735900238019445113268418239305) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29748915515 : Int) * (480456042640703332496252721702797342257552730320927077915396986199369025780747940572852218689992132944988670587172812744140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (14293046221189520938609976272025325073986475544974838477380967260130650094259327397612021356388879938995116103929969449030354764404296875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanP6) = N3.frac (14293046221189520938609976272025325073986475544974838477380967260130650094259327397612021356388879938995116103929969449030354764404296875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14293046221189520938609976272025325073986475544974838477380967260130650094259327397612021356388879938995116103929969449030354764404296875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (14293046221189520938609976272025325073986475544974838477380967260130650094259327397612021356388879938995116103929969449030354764404296875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanP6) / (13 : Rat)) = N3.frac (14293046221189520938609976272025325073986475544974838477380967260130650094259327397612021356388879938995116103929969449030354764404296875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((4721572160346869828319664998690788842551067587020732568225031685032261158616112835551775163532182713735900238019445113268418239305 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (14293046221189520938609976272025325073986475544974838477380967260130650094259327397612021356388879938995116103929969449030354764404296875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanH0) - ((q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanP6) / (13 : Rat))) = N3.frac (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((4721572160346869828319664998690788842551067587020732568225031685032261158616112835551775163532182713735900238019445113268418239305 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (14293046221189520938609976272025325073986475544974838477380967260130650094259327397612021356388879938995116103929969449030354764404296875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (18551099104905104427893440810975413702901987019394903536612296925081456070037807163323443815634737417205856598926783978374156584911567464054616416016408085 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanH0) + ((q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanP6) / (13 : Rat))) = N3.frac (18551099104905104427893440810975413702901987019394903536612296925081456070037807163323443815634737417205856598926783978374156584911567464054616416016408085) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59497831031 : Int) * 549755813888 - (29748915515 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G022082P01AtanUp - q11EdgeS001G022082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((18551099104905104427893440810975413702901987019394903536612296925081456070037807163323443815634737417205856598926783978374156584911567464054616416016408085 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanH0) + ((q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P01AtanUp - q11EdgeS001G022082P01AtanDown)) = N3.frac (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082P01AtanSeries.lo = N3.frac (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_77a894e0cf893206
  have hBridge52 : q11EdgeS001G022082P01AtanSeries.hi = N3.frac (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_791b38e111a3006f
  have hInt53 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanH0) - ((q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanP6) / (13 : Rat))) = q11EdgeS001G022082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanH0) + ((q11EdgeS001G022082P01AtanDown * q11EdgeS001G022082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P01AtanUp - q11EdgeS001G022082P01AtanDown)) = q11EdgeS001G022082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8a085e34f5ea3cc5 : q11EdgeS001G022082P01AtanShifted.lo = N3.frac (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fa2e8956e3a4f8b : q11EdgeS001G022082P01AtanShifted.hi = N3.frac (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanShifted_exact : atanS q11EdgeS001G022082P01AtanReduced = q11EdgeS001G022082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082P01AtanReduced q11EdgeS001G022082P01AtanRatio q11EdgeS001G022082P01AtanIndex q11EdgeS001G022082P01AtanSeries q11EdgeS001G022082P01AtanShifted
    q11EdgeS001G022082P01AtanIndex_exact q11EdgeS001G022082P01AtanRatio_exact q11EdgeS001G022082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P01AtanSeries.lo = N3.frac (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_77a894e0cf893206
  have hBridge5 : q11EdgeS001G022082P01AtanSeries.hi = N3.frac (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_791b38e111a3006f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082P01AtanSeries.lo) = N3.frac (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082P01AtanSeries.hi) = N3.frac (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082P01AtanShifted.lo = N3.frac (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a085e34f5ea3cc5
  have hBridge17 : q11EdgeS001G022082P01AtanShifted.hi = N3.frac (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0fa2e8956e3a4f8b
  have hInt18 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082P01AtanSeries.lo) = q11EdgeS001G022082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082P01AtanSeries.hi) = q11EdgeS001G022082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cde22ca9128e7fe2 : q11EdgeS001G022082P01AtanPositive.lo = N3.frac (49636575458947077493850629217387222362880513955778405257171572838333247076741423528847849486358223380439696886390850174375043789532915927399261205806504166462049826287611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2e3d1eda17f85b6 : q11EdgeS001G022082P01AtanPositive.hi = N3.frac (49636575458976841711523643554452304268783979457566612508510908134034012582878629067601639450078227648675660291062895766234555445397785806055169478362711210073846461059077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P01AtanPositive_exact : atanP q11EdgeS001G022082P01AtanMagnitude = q11EdgeS001G022082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082P01AtanMagnitude q11EdgeS001G022082P01AtanReduced q11EdgeS001G022082P01AtanShifted q11EdgeS001G022082P01AtanPositive
    q11EdgeS001G022082P01AtanReduced_exact q11EdgeS001G022082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P01AtanMagnitude = N3.frac (317217385512574808903) (17165572356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17165572356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17165572356249999999 rfl
  have hInt7 : (1 : Int) * 17165572356250000000 < (317217385512574808903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300051813156324808902 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082P01AtanShifted.lo = N3.frac (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a085e34f5ea3cc5
  have hBridge24 : q11EdgeS001G022082P01AtanShifted.hi = N3.frac (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0fa2e8956e3a4f8b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (18551099105217203068360823335084486961105185652745501910494451633645133993613634733403203098212683059101486472508314527274111665984732978224701511922884117 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49636575458947077493850629217387222362880513955778405257171572838333247076741423528847849486358223380439696886390850174375043789532915927399261205806504166462049826287611 : Int) * 100000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P01AtanShifted.hi) = N3.frac (49636575458947077493850629217387222362880513955778405257171572838333247076741423528847849486358223380439696886390850174375043789532915927399261205806504166462049826287611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (18551099104905102626969616941095775438044976744203944214316378258251807920035932386861531938959485318091165693927911664989527489735416886229916101075001835 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49636575458976841711523643554452304268783979457566612508510908134034012582878629067601639450078227648675660291062895766234555445397785806055169478362711210073846461059077 : Int) * 200000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P01AtanShifted.lo) = N3.frac (49636575458976841711523643554452304268783979457566612508510908134034012582878629067601639450078227648675660291062895766234555445397785806055169478362711210073846461059077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082P01AtanPositive.lo = N3.frac (49636575458947077493850629217387222362880513955778405257171572838333247076741423528847849486358223380439696886390850174375043789532915927399261205806504166462049826287611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cde22ca9128e7fe2
  have hBridge46 : q11EdgeS001G022082P01AtanPositive.hi = N3.frac (49636575458976841711523643554452304268783979457566612508510908134034012582878629067601639450078227648675660291062895766234555445397785806055169478362711210073846461059077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2e3d1eda17f85b6
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (49636575458947077493850629217387222362880513955778405257171572838333247076741423528847849486358223380439696886390850174375043789532915927399261205806504166462049826287611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49636575458947077493850629217387222362880513955778405257171572838333247076741423528847849486358223380439696886390850174375043789532915927399261205806504166462049826287611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P01AtanShifted.hi) = q11EdgeS001G022082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (49636575458976841711523643554452304268783979457566612508510908134034012582878629067601639450078227648675660291062895766234555445397785806055169478362711210073846461059077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49636575458976841711523643554452304268783979457566612508510908134034012582878629067601639450078227648675660291062895766234555445397785806055169478362711210073846461059077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P01AtanShifted.lo) = q11EdgeS001G022082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082P01AtanValue_exact : atanI q11EdgeS001G022082P01AtanArgument = q11EdgeS001G022082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082P01AtanArgument q11EdgeS001G022082P01AtanMagnitude q11EdgeS001G022082P01AtanPositive q11EdgeS001G022082P01AtanValue
    q11EdgeS001G022082P01AtanMagnitude_exact q11EdgeS001G022082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P01AtanArgument = N3.frac (317217385512574808903) (17165572356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17165572356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17165572356249999999 rfl
  have hInt7 : (0 : Int) * 17165572356250000000 ≤ (317217385512574808903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317217385512574808903 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P01AtanPositive.lo = N3.frac (49636575458947077493850629217387222362880513955778405257171572838333247076741423528847849486358223380439696886390850174375043789532915927399261205806504166462049826287611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cde22ca9128e7fe2
  have hBridge10 : q11EdgeS001G022082P01AtanPositive.hi = N3.frac (49636575458976841711523643554452304268783979457566612508510908134034012582878629067601639450078227648675660291062895766234555445397785806055169478362711210073846461059077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2e3d1eda17f85b6
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1667668967429 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (49636575458947077493850629217387222362880513955778405257171572838333247076741423528847849486358223380439696886390850174375043789532915927399261205806504166462049826287611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18285001869232716609253227261761977644854358774404098404708745305113360566707908971062197527773130945623673713400998799080291667359368931751745344881671431109205752283136 rfl
  have hInt13 : (49636575458947077493850629217387222362880513955778405257171572838333247076741423528847849486358223380439696886390850174375043789532915927399261205806504166462049826287611 : Int) * 1099511627776 < ((1667668967429 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14440912533439893150766332817605743371569345274781327163977968934031336445687457977782995411862068086439023970930931110057268551281746020771155828161528568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS001G022082P01AtanPositive.lo) = N3.frac (1667668967429) 1099511627776 := root129_rdn_cert (1667668967429 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1667668967431 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (49636575458976841711523643554452304268783979457566612508510908134034012582878629067601639450078227648675660291062895766234555445397785806055169478362711210073846461059077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18285190889695287504247403993078074419043048446177979949821007328160043465375195521210881849929787048088828178206064338370948824107557737248319145921611564562749170122751 rfl
  have hInt17 : (49636575458976841711523643554452304268783979457566612508510908134034012582878629067601639450078227648675660291062895766234555445397785806055169478362711210073846461059077 : Int) * 1099511627776 ≤ (1667668967431 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14440723512977322255772156086289646597380655603007445618865706910984653547020171427634311089705411983973869506125865570766611394533557215274582027121588435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS001G022082P01AtanPositive.hi) = N3.frac (1667668967431) 1099511627776 := root129_rup_cert (1667668967431 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082P01AtanValue.lo = N3.frac (1667668967429) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G022082P01AtanValue.hi = N3.frac (1667668967431) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667668967429 : Int) * 1099511627776 = (1667668967429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082P01AtanPositive.lo) = q11EdgeS001G022082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667668967431 : Int) * 1099511627776 = (1667668967431 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082P01AtanPositive.hi) = q11EdgeS001G022082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082P01 : EV := ⟨⟨((-469096603405 : Rat) / 1099511627776), ((-234548301701 : Rat) / 549755813888)⟩, ⟨((1555354082909 : Rat) / 2199023255552), ((1555354082911 : Rat) / 2199023255552)⟩, ⟨((1667668967429 : Rat) / 1099511627776), ((1667668967431 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G022082P01AtU_exact : edge q11EdgeS001G022082P01U q11EdgeS001G022082Y = q11EdgeS001G022082P01 := by
  refine q11Edge082_exact q11EdgeS001G022082P01U q11EdgeS001G022082Y q11EdgeS001G022082P01LogArgument q11EdgeS001G022082P01AtanArgument q11EdgeS001G022082P01LogValue q11EdgeS001G022082P01AtanValue q11EdgeS001G022082P01
    q11EdgeS001G022082P01LogArgument_exact q11EdgeS001G022082P01AtanArgument_exact q11EdgeS001G022082P01LogValue_exact q11EdgeS001G022082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P01U = N3.frac (317217385512574808903) (156609604888471422500) := rfl
  have hBridge5 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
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
  have hInt17 : 0 < (156609604888471422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156609604888471422499 rfl
  have hInt18 : (0 : Int) * 156609604888471422500 ≤ (317217385512574808903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317217385512574808903 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082P01LogValue.lo = N3.frac (1555354082909) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G022082P01LogValue.hi = N3.frac (1555354082911) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1555354082909 : Int) * (2199023255552 : Int) = (1555354082909 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.lo) = N3.frac (1555354082909) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1555354082911 : Int) * (2199023255552 : Int) = (1555354082911 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.hi) = N3.frac (1555354082911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082P01AtanValue.lo = N3.frac (1667668967429) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G022082P01AtanValue.hi = N3.frac (1667668967431) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1555354082909 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-643669172643 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.lo) - (1 : Rat)) = N3.frac (-643669172643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (317217385512574808903 : Int) * (-643669172643 : Int) * (344388163192558841378866462720000 : Int) = (-204183052080854601719237840440629 : Int) * 156609604888471422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.lo) - (1 : Rat))) = N3.frac (-204183052080854601719237840440629) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (1667668967429 : Int) * (2152426019953492758617915392 : Int) = (357831154083440300432265625 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082P01AtanValue.lo) = N3.frac (357831154083440300432265625) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-204183052080854601719237840440629 : Int) * 2152426019953492758617915392 + (357831154083440300432265625 : Int) * 344388163192558841378866462720000) * (344388163192558841378866462720000 : Int) = (-146930067427504153650075340440629 : Int) * 344388163192558841378866462720000 * 2152426019953492758617915392 := rfl
  have hBridge57 : ((q11EdgeS001G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P01AtanValue.lo)) = N3.frac (-146930067427504153650075340440629) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1555354082911 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-643669172641 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.hi) - (1 : Rat)) = N3.frac (-643669172641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (317217385512574808903 : Int) * (-643669172641 : Int) * (344388163192558841378866462720000 : Int) = (-204183052080220166948212690822823 : Int) * 156609604888471422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.hi) - (1 : Rat))) = N3.frac (-204183052080220166948212690822823) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (1667668967431 : Int) * (2152426019953492758617915392 : Int) = (357831154083869439741171875 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082P01AtanValue.hi) = N3.frac (357831154083869439741171875) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-204183052080220166948212690822823 : Int) * 2152426019953492758617915392 + (357831154083869439741171875 : Int) * 344388163192558841378866462720000) * (344388163192558841378866462720000 : Int) = (-146930067426801056589625190822823 : Int) * 344388163192558841378866462720000 * 2152426019953492758617915392 := rfl
  have hBridge77 : ((q11EdgeS001G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P01AtanValue.hi)) = N3.frac (-146930067426801056589625190822823) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344388163192558841378866462720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-469096603405 : Int) * 344388163192558841378866462720000 ≤ (-146930067427504153650075340440629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63664608632874938105704686288896 rfl
  have hInt80 : (-146930067427504153650075340440629 : Int) * 1099511627776 < ((-469096603405 : Int)+1) * 344388163192558841378866462720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280723554559683903273161776431103 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P01AtanValue.lo))) = N3.frac (-469096603405) 1099511627776 := root129_rdn_cert (-469096603405 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344388163192558841378866462720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-469096603402 : Int)-1) * 344388163192558841378866462720000 < (-146930067426801056589625190822823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147951675667821932924591094628351 rfl
  have hInt84 : (-146930067426801056589625190822823 : Int) * 1099511627776 ≤ (-469096603402 : Int) * 344388163192558841378866462720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196436487524736908454275368091648 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P01AtanValue.hi))) = N3.frac (-469096603402) 1099511627776 := root129_rup_cert (-469096603402 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082P01.g.lo = N3.frac (-469096603405) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-469096603405 : Int) * 1099511627776 = (-469096603405 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P01AtanValue.lo))) = q11EdgeS001G022082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082P01.g.hi = N3.frac (-234548301701) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-469096603402 : Int) * 549755813888 = (-234548301701 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P01AtanValue.hi))) = q11EdgeS001G022082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082P01.l.lo = N3.frac (1555354082909) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1555354082909 : Int) * 2199023255552 = (1555354082909 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.lo) = q11EdgeS001G022082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082P01.l.hi = N3.frac (1555354082911) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1555354082911 : Int) * 2199023255552 = (1555354082911 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P01LogValue.hi) = q11EdgeS001G022082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082P01.a.lo = N3.frac (1667668967429) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1667668967429 : Int) * 1099511627776 = (1667668967429 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G022082P01AtanValue.lo = q11EdgeS001G022082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082P01.a.hi = N3.frac (1667668967431) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1667668967431 : Int) * 1099511627776 = (1667668967431 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G022082P01AtanValue.hi = q11EdgeS001G022082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082P01_exact : edge (q11EdgeS001G022082X - pinnedEdge 1) q11EdgeS001G022082Y = q11EdgeS001G022082P01 := by
  rw [q11EdgeS001G022082P01U_exact]
  exact q11EdgeS001G022082P01AtU_exact

end Li2Lean.P0.Q11Data
end
