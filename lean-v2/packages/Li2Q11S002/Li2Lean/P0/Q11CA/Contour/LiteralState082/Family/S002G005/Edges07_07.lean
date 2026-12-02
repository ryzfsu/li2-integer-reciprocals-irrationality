/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G005.Coordinates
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
def q11EdgeS002G005082P07U : Rat := ((31897508215724555683 : Rat) / 25107819780642600625)
def q11EdgeS002G005082P07LogArgument : Rat := ((1031586473163912076366022352627767596489 : Rat) / 630402614137227849766443660563250390625)
def q11EdgeS002G005082P07AtanArgument : Rat := ((31897508215724555683 : Rat) / 3759713126250000000)
theorem q11EdgeS002G005082P07U_exact : q11EdgeS002G005082X - pinnedEdge 7 = q11EdgeS002G005082P07U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25107819780642600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 32 - (36 : Int) * 200862558245140805000) * (25107819780642600625 : Int) = (31897508215724555683 : Int) * 200862558245140805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G005082X - pinnedEdge 7) = N3.frac (31897508215724555683) (25107819780642600625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082P07U = N3.frac (31897508215724555683) (25107819780642600625) := rfl
  have hInt9 : (25107819780642600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25107819780642600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31897508215724555683 : Int) * 25107819780642600625 = (31897508215724555683 : Int) * 25107819780642600625 := rfl
  have hBridge12 : (q11EdgeS002G005082X - pinnedEdge 7) = q11EdgeS002G005082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082P07LogArgument_exact : q11EdgeS002G005082P07U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082P07LogArgument := by
  have hBridge1 : q11EdgeS002G005082P07U = N3.frac (31897508215724555683) (25107819780642600625) := rfl
  have hInt2 : (25107819780642600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25107819780642600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (630402614137227849766443660563250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31897508215724555683 : Int) * (31897508215724555683 : Int) * (630402614137227849766443660563250390625 : Int) = (1017451030372215527926959852627767596489 : Int) * 25107819780642600625 * 25107819780642600625 := rfl
  have hBridge6 : (q11EdgeS002G005082P07U * q11EdgeS002G005082P07U) = N3.frac (1017451030372215527926959852627767596489) (630402614137227849766443660563250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07U ^ 2) = (q11EdgeS002G005082P07U * q11EdgeS002G005082P07U) := pow_two q11EdgeS002G005082P07U
  have hBridge8 : (q11EdgeS002G005082P07U ^ 2) = N3.frac (1017451030372215527926959852627767596489) (630402614137227849766443660563250390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt10 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6015541002000000 : Int) * (6015541002000000 : Int) * (1613830692191303295402095771041921 : Int) = (36186733546743164004000000000000 : Int) * 40172511649028161 * 40172511649028161 := rfl
  have hBridge14 : (q11EdgeS002G005082Y * q11EdgeS002G005082Y) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G005082Y ^ 2) = (q11EdgeS002G005082Y * q11EdgeS002G005082Y) := pow_two q11EdgeS002G005082Y
  have hBridge16 : (q11EdgeS002G005082Y ^ 2) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := hBridge15.trans hBridge14
  have hInt17 : (630402614137227849766443660563250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (630402614137227849766443660563250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1017451030372215527926959852627767596489 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 630402614137227849766443660563250390625) * (630402614137227849766443660563250390625 : Int) = (1031586473163912076366022352627767596489 : Int) * 630402614137227849766443660563250390625 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082P07U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (1031586473163912076366022352627767596489) (630402614137227849766443660563250390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082P07LogArgument = N3.frac (1031586473163912076366022352627767596489) (630402614137227849766443660563250390625) := rfl
  have hInt23 : (630402614137227849766443660563250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (630402614137227849766443660563250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1031586473163912076366022352627767596489 : Int) * 630402614137227849766443660563250390625 = (1031586473163912076366022352627767596489 : Int) * 630402614137227849766443660563250390625 := rfl
  have hBridge26 : ((q11EdgeS002G005082P07U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082P07AtanArgument_exact : q11EdgeS002G005082P07U / q11EdgeS002G005082Y = q11EdgeS002G005082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G005082P07U = N3.frac (31897508215724555683) (25107819780642600625) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (25107819780642600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3759713126250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31897508215724555683 : Int) * 40172511649028161 * (3759713126250000000 : Int) = (31897508215724555683 : Int) * 25107819780642600625 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082P07U / q11EdgeS002G005082Y) = N3.frac (31897508215724555683) (3759713126250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082P07AtanArgument = N3.frac (31897508215724555683) (3759713126250000000) := rfl
  have hInt10 : (3759713126250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3759713126250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31897508215724555683 : Int) * 3759713126250000000 = (31897508215724555683 : Int) * 3759713126250000000 := rfl
  have hBridge13 : (q11EdgeS002G005082P07U / q11EdgeS002G005082Y) = q11EdgeS002G005082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082P07LogK : Int := 1
def q11EdgeS002G005082P07LogDown : Rat := ((224904151899 : Rat) / 274877906944)
def q11EdgeS002G005082P07LogUp : Rat := ((899616607597 : Rat) / 1099511627776)
def q11EdgeS002G005082P07LogY : Rat := ((-49973755045 : Rat) / 499782058843)
theorem q11EdgeS002G005082P07LogK_exact : logRed q11EdgeS002G005082P07LogArgument = q11EdgeS002G005082P07LogK := by
  have hBridge1 : q11EdgeS002G005082P07LogArgument = N3.frac (1031586473163912076366022352627767596489) (630402614137227849766443660563250390625) := rfl
  have hInt2 : (630402614137227849766443660563250390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-265918908262635444629818485360004822466 : Int) * 1031586473163912076366022352627767596489 + (435147860383928501917380205893062195763 : Int) * 630402614137227849766443660563250390625 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082P07LogArgument.num = (1031586473163912076366022352627767596489 : Int) ∧ q11EdgeS002G005082P07LogArgument.den = (630402614137227849766443660563250390625 : Nat) := N3.canonical hInt2 (-265918908262635444629818485360004822466) (435147860383928501917380205893062195763) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1031586473163912076366022352627767596489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1031586473163912076366022352627767596489 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1031586473163912076366022352627767596489 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 630402614137227849766443660563250390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (630402614137227849766443660563250390625 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 630402614137227849766443660563250390625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (630402614137227849766443660563250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1260805228274455699532887321126500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1031586473163912076366022352627767596489 : Int) * 1 * (1260805228274455699532887321126500781250 : Int) = (1031586473163912076366022352627767596489 : Int) * 630402614137227849766443660563250390625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082P07LogArgument / pow2z (1 : Int)) = N3.frac (1031586473163912076366022352627767596489) (1260805228274455699532887321126500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1260805228274455699532887321126500781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260805228274455699532887321126500781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1031586473163912076366022352627767596489 : Int) * 3 ≤ (4 : Int) * 1260805228274455699532887321126500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1948461493606086569033482226622700335533 rfl
  have hBridge42 : (q11EdgeS002G005082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1260805228274455699532887321126500781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260805228274455699532887321126500781249 rfl
  have hInt45 : (2 : Int) * 1260805228274455699532887321126500781250 ≤ (1031586473163912076366022352627767596489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 573148962942824830032292415630301226967 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G005082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G005082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1031586473163912076366022352627767596489 : Int) - (Nat.log2 630402614137227849766443660563250390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G005082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G005082P07LogDown_exact : rdn (q11EdgeS002G005082P07LogArgument / pow2z q11EdgeS002G005082P07LogK) = q11EdgeS002G005082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G005082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P07LogArgument = N3.frac (1031586473163912076366022352627767596489) (630402614137227849766443660563250390625) := rfl
  have hInt10 : (630402614137227849766443660563250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1260805228274455699532887321126500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1031586473163912076366022352627767596489 : Int) * 1 * (1260805228274455699532887321126500781250 : Int) = (1031586473163912076366022352627767596489 : Int) * 630402614137227849766443660563250390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P07LogArgument / pow2z q11EdgeS002G005082P07LogK) = N3.frac (1031586473163912076366022352627767596489) (1260805228274455699532887321126500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1260805228274455699532887321126500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899616607596 : Int) * 1260805228274455699532887321126500781250 ≤ (1031586473163912076366022352627767596489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 589690708186082049414927030278848103464 rfl
  have hInt18 : (1031586473163912076366022352627767596489 : Int) * 1099511627776 < ((899616607596 : Int)+1) * 1260805228274455699532887321126500781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 671114520088373650117960290847652677785 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082P07LogArgument / pow2z q11EdgeS002G005082P07LogK)) = N3.frac (899616607596) 1099511627776 := root129_rdn_cert (899616607596 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P07LogDown = N3.frac (224904151899) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899616607596 : Int) * 274877906944 = (224904151899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082P07LogArgument / pow2z q11EdgeS002G005082P07LogK)) = q11EdgeS002G005082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P07LogUp_exact : rup (q11EdgeS002G005082P07LogArgument / pow2z q11EdgeS002G005082P07LogK) = q11EdgeS002G005082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G005082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P07LogArgument = N3.frac (1031586473163912076366022352627767596489) (630402614137227849766443660563250390625) := rfl
  have hInt10 : (630402614137227849766443660563250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1260805228274455699532887321126500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1031586473163912076366022352627767596489 : Int) * 1 * (1260805228274455699532887321126500781250 : Int) = (1031586473163912076366022352627767596489 : Int) * 630402614137227849766443660563250390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P07LogArgument / pow2z q11EdgeS002G005082P07LogK) = N3.frac (1031586473163912076366022352627767596489) (1260805228274455699532887321126500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1260805228274455699532887321126500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899616607597 : Int)-1) * 1260805228274455699532887321126500781250 < (1031586473163912076366022352627767596489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 589690708186082049414927030278848103463 rfl
  have hInt18 : (1031586473163912076366022352627767596489 : Int) * 1099511627776 ≤ (899616607597 : Int) * 1260805228274455699532887321126500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 671114520088373650117960290847652677786 rfl
  have hBridge19 : (rup (q11EdgeS002G005082P07LogArgument / pow2z q11EdgeS002G005082P07LogK)) = N3.frac (899616607597) 1099511627776 := root129_rup_cert (899616607597 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P07LogUp = N3.frac (899616607597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899616607597 : Int) * 1099511627776 = (899616607597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082P07LogArgument / pow2z q11EdgeS002G005082P07LogK)) = q11EdgeS002G005082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P07LogY_exact : logCoordinate q11EdgeS002G005082P07LogDown = q11EdgeS002G005082P07LogY := by
  have hBridge1 : q11EdgeS002G005082P07LogDown = N3.frac (224904151899) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((224904151899 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49973755045 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082P07LogDown - (1 : Rat)) = N3.frac (-49973755045) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((224904151899 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (499782058843 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082P07LogDown + (1 : Rat)) = N3.frac (499782058843) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49973755045 : Int) * 274877906944 * (499782058843 : Int) = (-49973755045 : Int) * 274877906944 * (499782058843 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082P07LogDown - (1 : Rat)) / (q11EdgeS002G005082P07LogDown + (1 : Rat))) = N3.frac (-49973755045) (499782058843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082P07LogDown = ((q11EdgeS002G005082P07LogDown - (1 : Rat)) / (q11EdgeS002G005082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082P07LogDown = N3.frac (-49973755045) (499782058843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt23 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49973755045 : Int) * 499782058843 = (-49973755045 : Int) * 499782058843 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082P07LogDown = q11EdgeS002G005082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082P07LogH0 : Rat := ((676072938400306821531162380195649388336650618273455897201996777312348873825209712130979241182074382568281235954114418332 : Rat) / 673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557)
def q11EdgeS002G005082P07LogH1 : Rat := ((904635097412151006251042277196517779040669305460432730122693153783732908897293631243504645775591 : Rat) / 2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893)
def q11EdgeS002G005082P07LogH2 : Rat := ((10877569750179121365872287547223587540547857754615034225134138349186280032 : Rat) / 53999185560332569555635425523579792478684941184162677187427246210069200785)
def q11EdgeS002G005082P07LogH3 : Rat := ((6225144479331751228294209911049165965536212729599 : Rat) / 43237032749286063562329397507140336812220817864293)
def q11EdgeS002G005082P07LogH4 : Rat := ((2770079555494506026053364 : Rat) / 24728428527793443535366251)
def q11EdgeS002G005082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P07LogP1 : Rat := ((2497376193297662952025 : Rat) / 249782106341347914498649)
def q11EdgeS002G005082P07LogP2 : Rat := ((6236887850849925988939275514658237451600625 : Rat) / 62391100648320438040879361482164988185022825201)
def q11EdgeS002G005082P07LogP3 : Rat := ((15575855238980030429721774868095736991126362737747480098835015625 : Rat) / 15584180536892516466272850078955207064555538581287929924221427477653449)
def q11EdgeS002G005082P07LogP4 : Rat := ((38898770064079408648351577877023321613088262619029523606890730881882185139374500390625 : Rat) / 3892649440108850984024007041857503072927346030743382808255157636726353741765971021359800690401)
def q11EdgeS002G005082P07LogP5 : Rat := ((97144862306591722347327114476348170923250428603618998148039187994238984783803147003659875238907953134765625 : Rat) / 972314176398857436285178800468277833449220523157364394372749221649008716310621139824090451492092857460184427981768249)
def q11EdgeS002G005082P07LogP6 : Rat := ((242607266425661660849323055566952134906175359170448311903923887314982214415308346229505357434593341419779935977110313593994140625 : Rat) / 242866683006459522780294286973967777835100531627705371713215244002258073117013290579886632011016319600249641504105306665675720656263341595601)
theorem q11EdgeS002G005082P07LogH6_exact : hsum (q11EdgeS002G005082P07LogY ^ 2) 6 0 = q11EdgeS002G005082P07LogH6 := by
  have hBridge1 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt2 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge6 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge8 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082P07LogH5_exact : hsum (q11EdgeS002G005082P07LogY ^ 2) 5 1 = q11EdgeS002G005082P07LogH5 := by
  have hBridge1 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt2 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge6 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge8 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2497376193297662952025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 249782106341347914498649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH6)) = q11EdgeS002G005082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P07LogY ^ 2) 5 0 q11EdgeS002G005082P07LogH6 q11EdgeS002G005082P07LogH5 q11EdgeS002G005082P07LogH6_exact hBridge32
theorem q11EdgeS002G005082P07LogH4_exact : hsum (q11EdgeS002G005082P07LogY ^ 2) 4 2 = q11EdgeS002G005082P07LogH4 := by
  have hBridge1 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt2 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge6 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge8 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P07LogH4 = N3.frac (2770079555494506026053364) (24728428527793443535366251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2747603169754827059485139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2497376193297662952025 : Int) * (1 : Int) * (2747603169754827059485139 : Int) = (2497376193297662952025 : Int) * 249782106341347914498649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH5) = N3.frac (2497376193297662952025) (2747603169754827059485139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2747603169754827059485139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24728428527793443535366251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2747603169754827059485139 + (2497376193297662952025 : Int) * 9) * (24728428527793443535366251 : Int) = (2770079555494506026053364 : Int) * 9 * 2747603169754827059485139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH5)) = N3.frac (2770079555494506026053364) (24728428527793443535366251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24728428527793443535366251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24728428527793443535366251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2770079555494506026053364 : Int) * 24728428527793443535366251 = (2770079555494506026053364 : Int) * 24728428527793443535366251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH5)) = q11EdgeS002G005082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P07LogY ^ 2) 4 1 q11EdgeS002G005082P07LogH5 q11EdgeS002G005082P07LogH4 q11EdgeS002G005082P07LogH5_exact hBridge32
theorem q11EdgeS002G005082P07LogH3_exact : hsum (q11EdgeS002G005082P07LogY ^ 2) 3 3 = q11EdgeS002G005082P07LogH3 := by
  have hBridge1 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt2 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge6 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge8 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P07LogH3 = N3.frac (6225144479331751228294209911049165965536212729599) (43237032749286063562329397507140336812220817864293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P07LogH4 = N3.frac (2770079555494506026053364) (24728428527793443535366251) := rfl
  have hInt19 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24728428527793443535366251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6176718964183723366047056786734333830317259694899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2497376193297662952025 : Int) * (2770079555494506026053364 : Int) * (6176718964183723366047056786734333830317259694899 : Int) = (6917930735432551749593303473547447888421862100 : Int) * 249782106341347914498649 * 24728428527793443535366251 := rfl
  have hBridge23 : ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH4) = N3.frac (6917930735432551749593303473547447888421862100) (6176718964183723366047056786734333830317259694899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6176718964183723366047056786734333830317259694899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43237032749286063562329397507140336812220817864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6176718964183723366047056786734333830317259694899 + (6917930735432551749593303473547447888421862100 : Int) * 7) * (43237032749286063562329397507140336812220817864293 : Int) = (6225144479331751228294209911049165965536212729599 : Int) * 7 * 6176718964183723366047056786734333830317259694899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH4)) = N3.frac (6225144479331751228294209911049165965536212729599) (43237032749286063562329397507140336812220817864293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43237032749286063562329397507140336812220817864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43237032749286063562329397507140336812220817864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6225144479331751228294209911049165965536212729599 : Int) * 43237032749286063562329397507140336812220817864293 = (6225144479331751228294209911049165965536212729599 : Int) * 43237032749286063562329397507140336812220817864293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH4)) = q11EdgeS002G005082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P07LogY ^ 2) 3 2 q11EdgeS002G005082P07LogH4 q11EdgeS002G005082P07LogH3 q11EdgeS002G005082P07LogH4_exact hBridge32
theorem q11EdgeS002G005082P07LogH2_exact : hsum (q11EdgeS002G005082P07LogY ^ 2) 2 4 = q11EdgeS002G005082P07LogH2 := by
  have hBridge1 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt2 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge6 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge8 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P07LogH2 = N3.frac (10877569750179121365872287547223587540547857754615034225134138349186280032) (53999185560332569555635425523579792478684941184162677187427246210069200785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P07LogH3 = N3.frac (6225144479331751228294209911049165965536212729599) (43237032749286063562329397507140336812220817864293) := rfl
  have hInt19 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43237032749286063562329397507140336812220817864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10799837112066513911127085104715958495736988236832535437485449242013840157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2497376193297662952025 : Int) * (6225144479331751228294209911049165965536212729599 : Int) * (10799837112066513911127085104715958495736988236832535437485449242013840157 : Int) = (15546527622521490949040488501525808962173903556499757529737821434487975 : Int) * 249782106341347914498649 * 43237032749286063562329397507140336812220817864293 := rfl
  have hBridge23 : ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH3) = N3.frac (15546527622521490949040488501525808962173903556499757529737821434487975) (10799837112066513911127085104715958495736988236832535437485449242013840157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10799837112066513911127085104715958495736988236832535437485449242013840157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53999185560332569555635425523579792478684941184162677187427246210069200785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10799837112066513911127085104715958495736988236832535437485449242013840157 + (15546527622521490949040488501525808962173903556499757529737821434487975 : Int) * 5) * (53999185560332569555635425523579792478684941184162677187427246210069200785 : Int) = (10877569750179121365872287547223587540547857754615034225134138349186280032 : Int) * 5 * 10799837112066513911127085104715958495736988236832535437485449242013840157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH3)) = N3.frac (10877569750179121365872287547223587540547857754615034225134138349186280032) (53999185560332569555635425523579792478684941184162677187427246210069200785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53999185560332569555635425523579792478684941184162677187427246210069200785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53999185560332569555635425523579792478684941184162677187427246210069200785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10877569750179121365872287547223587540547857754615034225134138349186280032 : Int) * 53999185560332569555635425523579792478684941184162677187427246210069200785 = (10877569750179121365872287547223587540547857754615034225134138349186280032 : Int) * 53999185560332569555635425523579792478684941184162677187427246210069200785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH3)) = q11EdgeS002G005082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P07LogY ^ 2) 2 3 q11EdgeS002G005082P07LogH3 q11EdgeS002G005082P07LogH2 q11EdgeS002G005082P07LogH3_exact hBridge32
theorem q11EdgeS002G005082P07LogH1_exact : hsum (q11EdgeS002G005082P07LogY ^ 2) 1 5 = q11EdgeS002G005082P07LogH1 := by
  have hBridge1 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt2 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge6 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge8 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P07LogH1 = N3.frac (904635097412151006251042277196517779040669305460432730122693153783732908897293631243504645775591) (2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P07LogH2 = N3.frac (10877569750179121365872287547223587540547857754615034225134138349186280032) (53999185560332569555635425523579792478684941184162677187427246210069200785) := rfl
  have hInt19 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53999185560332569555635425523579792478684941184162677187427246210069200785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2497376193297662952025 : Int) * (10877569750179121365872287547223587540547857754615034225134138349186280032 : Int) * (2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893 : Int) = (5433076747006428941496650527434569194452372358711301415751739699945194549354325309390686292960 : Int) * 249782106341347914498649 * 53999185560332569555635425523579792478684941184162677187427246210069200785 := rfl
  have hBridge23 : ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH2) = N3.frac (5433076747006428941496650527434569194452372358711301415751739699945194549354325309390686292960) (2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893 + (5433076747006428941496650527434569194452372358711301415751739699945194549354325309390686292960 : Int) * 3) * (2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893 : Int) = (904635097412151006251042277196517779040669305460432730122693153783732908897293631243504645775591 : Int) * 3 * 2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH2)) = N3.frac (904635097412151006251042277196517779040669305460432730122693153783732908897293631243504645775591) (2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (904635097412151006251042277196517779040669305460432730122693153783732908897293631243504645775591 : Int) * 2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893 = (904635097412151006251042277196517779040669305460432730122693153783732908897293631243504645775591 : Int) * 2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH2)) = q11EdgeS002G005082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P07LogY ^ 2) 1 4 q11EdgeS002G005082P07LogH2 q11EdgeS002G005082P07LogH1 q11EdgeS002G005082P07LogH2_exact hBridge32
theorem q11EdgeS002G005082P07LogH0_exact : hsum (q11EdgeS002G005082P07LogY ^ 2) 0 6 = q11EdgeS002G005082P07LogH0 := by
  have hBridge1 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt2 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge6 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge8 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P07LogH0 = N3.frac (676072938400306821531162380195649388336650618273455897201996777312348873825209712130979241182074382568281235954114418332) (673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P07LogH1 = N3.frac (904635097412151006251042277196517779040669305460432730122693153783732908897293631243504645775591) (2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893) := rfl
  have hInt19 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2497376193297662952025 : Int) * (904635097412151006251042277196517779040669305460432730122693153783732908897293631243504645775591 : Int) * (673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557 : Int) = (2259214155898618185533471471132849756340795725402371901681566709585833421949262232884558298054032348373427362749021775 : Int) * 249782106341347914498649 * 2697606061995433731928636880007249629538650799305164286120824242251363143043817917802341878447893 := rfl
  have hBridge23 : ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH1) = N3.frac (2259214155898618185533471471132849756340795725402371901681566709585833421949262232884558298054032348373427362749021775) (673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557 + (2259214155898618185533471471132849756340795725402371901681566709585833421949262232884558298054032348373427362749021775 : Int) * 1) * (673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557 : Int) = (676072938400306821531162380195649388336650618273455897201996777312348873825209712130979241182074382568281235954114418332 : Int) * 1 * 673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH1)) = N3.frac (676072938400306821531162380195649388336650618273455897201996777312348873825209712130979241182074382568281235954114418332) (673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (676072938400306821531162380195649388336650618273455897201996777312348873825209712130979241182074382568281235954114418332 : Int) * 673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557 = (676072938400306821531162380195649388336650618273455897201996777312348873825209712130979241182074382568281235954114418332 : Int) * 673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P07LogY ^ 2) * q11EdgeS002G005082P07LogH1)) = q11EdgeS002G005082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P07LogY ^ 2) 0 5 q11EdgeS002G005082P07LogH1 q11EdgeS002G005082P07LogH0 q11EdgeS002G005082P07LogH1_exact hBridge32
theorem q11EdgeS002G005082P07LogP0_exact : (q11EdgeS002G005082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P07LogP0 := by
  have hBridge1 : q11EdgeS002G005082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082P07LogP1_exact : (q11EdgeS002G005082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P07LogP1 := by
  have hBridge1 : q11EdgeS002G005082P07LogP1 = N3.frac (2497376193297662952025) (249782106341347914498649) := rfl
  have hBridge2 : q11EdgeS002G005082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt4 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge8 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge10 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2497376193297662952025 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 1 * 249782106341347914498649 := rfl
  have hBridge15 : (q11EdgeS002G005082P07LogP0 * (q11EdgeS002G005082P07LogY ^ 2)) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2497376193297662952025 : Int) * 249782106341347914498649 = (2497376193297662952025 : Int) * 249782106341347914498649 := rfl
  have hBridge19 : (q11EdgeS002G005082P07LogP0 * (q11EdgeS002G005082P07LogY ^ 2)) = q11EdgeS002G005082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P07LogY ^ 2) 0 q11EdgeS002G005082P07LogP0 q11EdgeS002G005082P07LogP1 q11EdgeS002G005082P07LogP0_exact hBridge19
theorem q11EdgeS002G005082P07LogP2_exact : (q11EdgeS002G005082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P07LogP2 := by
  have hBridge1 : q11EdgeS002G005082P07LogP2 = N3.frac (6236887850849925988939275514658237451600625) (62391100648320438040879361482164988185022825201) := rfl
  have hBridge2 : q11EdgeS002G005082P07LogP1 = N3.frac (2497376193297662952025) (249782106341347914498649) := rfl
  have hBridge3 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt4 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge8 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge10 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge9.trans hBridge8
  have hInt11 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62391100648320438040879361482164988185022825201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2497376193297662952025 : Int) * (2497376193297662952025 : Int) * (62391100648320438040879361482164988185022825201 : Int) = (6236887850849925988939275514658237451600625 : Int) * 249782106341347914498649 * 249782106341347914498649 := rfl
  have hBridge15 : (q11EdgeS002G005082P07LogP1 * (q11EdgeS002G005082P07LogY ^ 2)) = N3.frac (6236887850849925988939275514658237451600625) (62391100648320438040879361482164988185022825201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62391100648320438040879361482164988185022825201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62391100648320438040879361482164988185022825201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6236887850849925988939275514658237451600625 : Int) * 62391100648320438040879361482164988185022825201 = (6236887850849925988939275514658237451600625 : Int) * 62391100648320438040879361482164988185022825201 := rfl
  have hBridge19 : (q11EdgeS002G005082P07LogP1 * (q11EdgeS002G005082P07LogY ^ 2)) = q11EdgeS002G005082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P07LogY ^ 2) 1 q11EdgeS002G005082P07LogP1 q11EdgeS002G005082P07LogP2 q11EdgeS002G005082P07LogP1_exact hBridge19
theorem q11EdgeS002G005082P07LogP3_exact : (q11EdgeS002G005082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P07LogP3 := by
  have hBridge1 : q11EdgeS002G005082P07LogP3 = N3.frac (15575855238980030429721774868095736991126362737747480098835015625) (15584180536892516466272850078955207064555538581287929924221427477653449) := rfl
  have hBridge2 : q11EdgeS002G005082P07LogP2 = N3.frac (6236887850849925988939275514658237451600625) (62391100648320438040879361482164988185022825201) := rfl
  have hBridge3 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt4 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge8 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge10 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge9.trans hBridge8
  have hInt11 : (62391100648320438040879361482164988185022825201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15584180536892516466272850078955207064555538581287929924221427477653449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6236887850849925988939275514658237451600625 : Int) * (2497376193297662952025 : Int) * (15584180536892516466272850078955207064555538581287929924221427477653449 : Int) = (15575855238980030429721774868095736991126362737747480098835015625 : Int) * 62391100648320438040879361482164988185022825201 * 249782106341347914498649 := rfl
  have hBridge15 : (q11EdgeS002G005082P07LogP2 * (q11EdgeS002G005082P07LogY ^ 2)) = N3.frac (15575855238980030429721774868095736991126362737747480098835015625) (15584180536892516466272850078955207064555538581287929924221427477653449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15584180536892516466272850078955207064555538581287929924221427477653449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15584180536892516466272850078955207064555538581287929924221427477653449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15575855238980030429721774868095736991126362737747480098835015625 : Int) * 15584180536892516466272850078955207064555538581287929924221427477653449 = (15575855238980030429721774868095736991126362737747480098835015625 : Int) * 15584180536892516466272850078955207064555538581287929924221427477653449 := rfl
  have hBridge19 : (q11EdgeS002G005082P07LogP2 * (q11EdgeS002G005082P07LogY ^ 2)) = q11EdgeS002G005082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P07LogY ^ 2) 2 q11EdgeS002G005082P07LogP2 q11EdgeS002G005082P07LogP3 q11EdgeS002G005082P07LogP2_exact hBridge19
theorem q11EdgeS002G005082P07LogP4_exact : (q11EdgeS002G005082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P07LogP4 := by
  have hBridge1 : q11EdgeS002G005082P07LogP4 = N3.frac (38898770064079408648351577877023321613088262619029523606890730881882185139374500390625) (3892649440108850984024007041857503072927346030743382808255157636726353741765971021359800690401) := rfl
  have hBridge2 : q11EdgeS002G005082P07LogP3 = N3.frac (15575855238980030429721774868095736991126362737747480098835015625) (15584180536892516466272850078955207064555538581287929924221427477653449) := rfl
  have hBridge3 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt4 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge8 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge10 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge9.trans hBridge8
  have hInt11 : (15584180536892516466272850078955207064555538581287929924221427477653449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3892649440108850984024007041857503072927346030743382808255157636726353741765971021359800690401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15575855238980030429721774868095736991126362737747480098835015625 : Int) * (2497376193297662952025 : Int) * (3892649440108850984024007041857503072927346030743382808255157636726353741765971021359800690401 : Int) = (38898770064079408648351577877023321613088262619029523606890730881882185139374500390625 : Int) * 15584180536892516466272850078955207064555538581287929924221427477653449 * 249782106341347914498649 := rfl
  have hBridge15 : (q11EdgeS002G005082P07LogP3 * (q11EdgeS002G005082P07LogY ^ 2)) = N3.frac (38898770064079408648351577877023321613088262619029523606890730881882185139374500390625) (3892649440108850984024007041857503072927346030743382808255157636726353741765971021359800690401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3892649440108850984024007041857503072927346030743382808255157636726353741765971021359800690401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3892649440108850984024007041857503072927346030743382808255157636726353741765971021359800690401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38898770064079408648351577877023321613088262619029523606890730881882185139374500390625 : Int) * 3892649440108850984024007041857503072927346030743382808255157636726353741765971021359800690401 = (38898770064079408648351577877023321613088262619029523606890730881882185139374500390625 : Int) * 3892649440108850984024007041857503072927346030743382808255157636726353741765971021359800690401 := rfl
  have hBridge19 : (q11EdgeS002G005082P07LogP3 * (q11EdgeS002G005082P07LogY ^ 2)) = q11EdgeS002G005082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P07LogY ^ 2) 3 q11EdgeS002G005082P07LogP3 q11EdgeS002G005082P07LogP4 q11EdgeS002G005082P07LogP3_exact hBridge19
theorem q11EdgeS002G005082P07LogP5_exact : (q11EdgeS002G005082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P07LogP5 := by
  have hBridge1 : q11EdgeS002G005082P07LogP5 = N3.frac (97144862306591722347327114476348170923250428603618998148039187994238984783803147003659875238907953134765625) (972314176398857436285178800468277833449220523157364394372749221649008716310621139824090451492092857460184427981768249) := rfl
  have hBridge2 : q11EdgeS002G005082P07LogP4 = N3.frac (38898770064079408648351577877023321613088262619029523606890730881882185139374500390625) (3892649440108850984024007041857503072927346030743382808255157636726353741765971021359800690401) := rfl
  have hBridge3 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt4 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge8 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge10 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge9.trans hBridge8
  have hInt11 : (3892649440108850984024007041857503072927346030743382808255157636726353741765971021359800690401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (972314176398857436285178800468277833449220523157364394372749221649008716310621139824090451492092857460184427981768249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38898770064079408648351577877023321613088262619029523606890730881882185139374500390625 : Int) * (2497376193297662952025 : Int) * (972314176398857436285178800468277833449220523157364394372749221649008716310621139824090451492092857460184427981768249 : Int) = (97144862306591722347327114476348170923250428603618998148039187994238984783803147003659875238907953134765625 : Int) * 3892649440108850984024007041857503072927346030743382808255157636726353741765971021359800690401 * 249782106341347914498649 := rfl
  have hBridge15 : (q11EdgeS002G005082P07LogP4 * (q11EdgeS002G005082P07LogY ^ 2)) = N3.frac (97144862306591722347327114476348170923250428603618998148039187994238984783803147003659875238907953134765625) (972314176398857436285178800468277833449220523157364394372749221649008716310621139824090451492092857460184427981768249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (972314176398857436285178800468277833449220523157364394372749221649008716310621139824090451492092857460184427981768249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (972314176398857436285178800468277833449220523157364394372749221649008716310621139824090451492092857460184427981768249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97144862306591722347327114476348170923250428603618998148039187994238984783803147003659875238907953134765625 : Int) * 972314176398857436285178800468277833449220523157364394372749221649008716310621139824090451492092857460184427981768249 = (97144862306591722347327114476348170923250428603618998148039187994238984783803147003659875238907953134765625 : Int) * 972314176398857436285178800468277833449220523157364394372749221649008716310621139824090451492092857460184427981768249 := rfl
  have hBridge19 : (q11EdgeS002G005082P07LogP4 * (q11EdgeS002G005082P07LogY ^ 2)) = q11EdgeS002G005082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P07LogY ^ 2) 4 q11EdgeS002G005082P07LogP4 q11EdgeS002G005082P07LogP5 q11EdgeS002G005082P07LogP4_exact hBridge19
theorem q11EdgeS002G005082P07LogP6_exact : (q11EdgeS002G005082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P07LogP6 := by
  have hBridge1 : q11EdgeS002G005082P07LogP6 = N3.frac (242607266425661660849323055566952134906175359170448311903923887314982214415308346229505357434593341419779935977110313593994140625) (242866683006459522780294286973967777835100531627705371713215244002258073117013290579886632011016319600249641504105306665675720656263341595601) := rfl
  have hBridge2 : q11EdgeS002G005082P07LogP5 = N3.frac (97144862306591722347327114476348170923250428603618998148039187994238984783803147003659875238907953134765625) (972314176398857436285178800468277833449220523157364394372749221649008716310621139824090451492092857460184427981768249) := rfl
  have hBridge3 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hInt4 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge8 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge10 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge9.trans hBridge8
  have hInt11 : (972314176398857436285178800468277833449220523157364394372749221649008716310621139824090451492092857460184427981768249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242866683006459522780294286973967777835100531627705371713215244002258073117013290579886632011016319600249641504105306665675720656263341595601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97144862306591722347327114476348170923250428603618998148039187994238984783803147003659875238907953134765625 : Int) * (2497376193297662952025 : Int) * (242866683006459522780294286973967777835100531627705371713215244002258073117013290579886632011016319600249641504105306665675720656263341595601 : Int) = (242607266425661660849323055566952134906175359170448311903923887314982214415308346229505357434593341419779935977110313593994140625 : Int) * 972314176398857436285178800468277833449220523157364394372749221649008716310621139824090451492092857460184427981768249 * 249782106341347914498649 := rfl
  have hBridge15 : (q11EdgeS002G005082P07LogP5 * (q11EdgeS002G005082P07LogY ^ 2)) = N3.frac (242607266425661660849323055566952134906175359170448311903923887314982214415308346229505357434593341419779935977110313593994140625) (242866683006459522780294286973967777835100531627705371713215244002258073117013290579886632011016319600249641504105306665675720656263341595601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242866683006459522780294286973967777835100531627705371713215244002258073117013290579886632011016319600249641504105306665675720656263341595601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242866683006459522780294286973967777835100531627705371713215244002258073117013290579886632011016319600249641504105306665675720656263341595601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (242607266425661660849323055566952134906175359170448311903923887314982214415308346229505357434593341419779935977110313593994140625 : Int) * 242866683006459522780294286973967777835100531627705371713215244002258073117013290579886632011016319600249641504105306665675720656263341595601 = (242607266425661660849323055566952134906175359170448311903923887314982214415308346229505357434593341419779935977110313593994140625 : Int) * 242866683006459522780294286973967777835100531627705371713215244002258073117013290579886632011016319600249641504105306665675720656263341595601 := rfl
  have hBridge19 : (q11EdgeS002G005082P07LogP5 * (q11EdgeS002G005082P07LogY ^ 2)) = q11EdgeS002G005082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P07LogY ^ 2) 5 q11EdgeS002G005082P07LogP5 q11EdgeS002G005082P07LogP6 q11EdgeS002G005082P07LogP5_exact hBridge19
def q11EdgeS002G005082P07LogPositive : QI := ⟨((541503403101 : Rat) / 1099511627776), ((541503403103 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082P07LogPositive_exact : logPos q11EdgeS002G005082P07LogArgument q11EdgeS002G005082P07LogK = q11EdgeS002G005082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082P07LogArgument q11EdgeS002G005082P07LogK q11EdgeS002G005082P07LogDown q11EdgeS002G005082P07LogUp q11EdgeS002G005082P07LogY q11EdgeS002G005082P07LogH0 q11EdgeS002G005082P07LogP6 q11EdgeS002G005082P07LogPositive
    q11EdgeS002G005082P07LogDown_exact q11EdgeS002G005082P07LogUp_exact q11EdgeS002G005082P07LogY_exact q11EdgeS002G005082P07LogH0_exact q11EdgeS002G005082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P07LogDown = N3.frac (224904151899) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G005082P07LogUp = N3.frac (899616607597) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082P07LogY = N3.frac (-49973755045) (499782058843) := rfl
  have hBridge7 : q11EdgeS002G005082P07LogH0 = N3.frac (676072938400306821531162380195649388336650618273455897201996777312348873825209712130979241182074382568281235954114418332) (673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557) := rfl
  have hBridge8 : q11EdgeS002G005082P07LogP6 = N3.frac (242607266425661660849323055566952134906175359170448311903923887314982214415308346229505357434593341419779935977110313593994140625) (242866683006459522780294286973967777835100531627705371713215244002258073117013290579886632011016319600249641504105306665675720656263341595601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (224904151899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224904151898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (499782058843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499782058842 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49973755045 : Int) * 1 < (0 : Int) * 499782058843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49973755044 rfl
  have hBridge16 : q11EdgeS002G005082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G005082P07LogY) = N3.frac (49973755045) (499782058843) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49973755045) (499782058843))
  have hInt18 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49973755045 : Int) * (676072938400306821531162380195649388336650618273455897201996777312348873825209712130979241182074382568281235954114418332 : Int) * (336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551 : Int) = (-33785903416170307252040840622016541707439857993345485832383287834286736074122642299788521554812961439436904472240760801626025484940 : Int) * 499782058843 * 673813724244408203345628908724516538580309822548053525300315210602763040403260449898094682884020350219907808591365396557 := rfl
  have hBridge22 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogH0) = N3.frac (-33785903416170307252040840622016541707439857993345485832383287834286736074122642299788521554812961439436904472240760801626025484940) (336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-33785903416170307252040840622016541707439857993345485832383287834286736074122642299788521554812961439436904472240760801626025484940 : Int) * (336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551 : Int) = (-67571806832340614504081681244033083414879715986690971664766575668573472148245284599577043109625922878873808944481521603252050969880 : Int) * 1 * 336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogH0)) = N3.frac (-67571806832340614504081681244033083414879715986690971664766575668573472148245284599577043109625922878873808944481521603252050969880) (336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (242866683006459522780294286973967777835100531627705371713215244002258073117013290579886632011016319600249641504105306665675720656263341595601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121380410857338581363278738293280292351168165048778428654641328798661147123438932817009958311998845666685260567694413402053303149385035965836468491949643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49973755045 : Int) * (242607266425661660849323055566952134906175359170448311903923887314982214415308346229505357434593341419779935977110313593994140625 : Int) * (121380410857338581363278738293280292351168165048778428654641328798661147123438932817009958311998845666685260567694413402053303149385035965836468491949643 : Int) = (12123996104493068541331937032973789587041001456998878341920449919003103941722287192617350083951537253300135038325893538489396766759033203125 : Int) * 499782058843 * 242866683006459522780294286973967777835100531627705371713215244002258073117013290579886632011016319600249641504105306665675720656263341595601 := rfl
  have hBridge32 : ((-q11EdgeS002G005082P07LogY) * q11EdgeS002G005082P07LogP6) = N3.frac (12123996104493068541331937032973789587041001456998878341920449919003103941722287192617350083951537253300135038325893538489396766759033203125) (121380410857338581363278738293280292351168165048778428654641328798661147123438932817009958311998845666685260567694413402053303149385035965836468491949643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (499782058843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49973755045 : Int) * (-49973755045 : Int) * (249782106341347914498649 : Int) = (2497376193297662952025 : Int) * 499782058843 * 499782058843 := rfl
  have hBridge37 : (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) = N3.frac (2497376193297662952025) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G005082P07LogY ^ 2) = (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogY) := pow_two q11EdgeS002G005082P07LogY
  have hBridge39 : (q11EdgeS002G005082P07LogY ^ 2) = N3.frac (2497376193297662952025) (249782106341347914498649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 249782106341347914498649 - (2497376193297662952025 : Int) * 1) * (249782106341347914498649 : Int) = (247284730148050251546624 : Int) * 1 * 249782106341347914498649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G005082P07LogY ^ 2)) = N3.frac (247284730148050251546624) (249782106341347914498649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (121380410857338581363278738293280292351168165048778428654641328798661147123438932817009958311998845666685260567694413402053303149385035965836468491949643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (249782106341347914498649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (120166822931254113021814859744716825001497113182499540349353974542098797114074723005631196016061972651120558644279718192225873450259822243120480117587968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (247284730148050251546624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (12123996104493068541331937032973789587041001456998878341920449919003103941722287192617350083951537253300135038325893538489396766759033203125 : Int) * 249782106341347914498649 * (120166822931254113021814859744716825001497113182499540349353974542098797114074723005631196016061972651120558644279718192225873450259822243120480117587968 : Int) = (12123996104493068541331937032973789587041001456998878341920449919003103941722287192617350083951537253300135038325893538489396766759033203125 : Int) * 121380410857338581363278738293280292351168165048778428654641328798661147123438932817009958311998845666685260567694413402053303149385035965836468491949643 * (247284730148050251546624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G005082P07LogY) * q11EdgeS002G005082P07LogP6) / ((1 : Rat) - (q11EdgeS002G005082P07LogY ^ 2))) = N3.frac (12123996104493068541331937032973789587041001456998878341920449919003103941722287192617350083951537253300135038325893538489396766759033203125) (120166822931254113021814859744716825001497113182499540349353974542098797114074723005631196016061972651120558644279718192225873450259822243120480117587968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (120166822931254113021814859744716825001497113182499540349353974542098797114074723005631196016061972651120558644279718192225873450259822243120480117587968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (60083411465627056510907429872358412500748556591249770174676987271049398557037361502815598008030986325560279322139859096112936725129911121560240058793984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (12123996104493068541331937032973789587041001456998878341920449919003103941722287192617350083951537253300135038325893538489396766759033203125 : Int) * (60083411465627056510907429872358412500748556591249770174676987271049398557037361502815598008030986325560279322139859096112936725129911121560240058793984 : Int) = (12123996104493068541331937032973789587041001456998878341920449919003103941722287192617350083951537253300135038325893538489396766759033203125 : Int) * 1 * 120166822931254113021814859744716825001497113182499540349353974542098797114074723005631196016061972651120558644279718192225873450259822243120480117587968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G005082P07LogY) * q11EdgeS002G005082P07LogP6) / ((1 : Rat) - (q11EdgeS002G005082P07LogY ^ 2)))) = N3.frac (12123996104493068541331937032973789587041001456998878341920449919003103941722287192617350083951537253300135038325893538489396766759033203125) (60083411465627056510907429872358412500748556591249770174676987271049398557037361502815598008030986325560279322139859096112936725129911121560240058793984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G005082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G005082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G005082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G005082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((899616607597 : Int) * 274877906944 - (224904151899 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G005082P07LogUp - q11EdgeS002G005082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899616607596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (224904151899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (899616607596 : Int) = (1 : Int) * 1099511627776 * (224904151899 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G005082P07LogUp - q11EdgeS002G005082P07LogDown) / q11EdgeS002G005082P07LogDown) = N3.frac (1) (899616607596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (60083411465627056510907429872358412500748556591249770174676987271049398557037361502815598008030986325560279322139859096112936725129911121560240058793984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (220305842040632540539993909531980845836078040834582490640482286660514461375803658843657192696113616527054357514512816685747434658809674112387546882244608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-67571806832340614504081681244033083414879715986690971664766575668573472148245284599577043109625922878873808944481521603252050969880 : Int) * 60083411465627056510907429872358412500748556591249770174676987271049398557037361502815598008030986325560279322139859096112936725129911121560240058793984 - (12123996104493068541331937032973789587041001456998878341920449919003103941722287192617350083951537253300135038325893538489396766759033203125 : Int) * 336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551) * (220305842040632540539993909531980845836078040834582490640482286660514461375803658843657192696113616527054357514512816685747434658809674112387546882244608 : Int) = (-44204963011027330643557312354814710855565993129175710647598874361167215260193792327487628422506403604488437541324980227805612468701100697170117908093165 : Int) * 336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551 * 60083411465627056510907429872358412500748556591249770174676987271049398557037361502815598008030986325560279322139859096112936725129911121560240058793984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P07LogY) * q11EdgeS002G005082P07LogP6) / ((1 : Rat) - (q11EdgeS002G005082P07LogY ^ 2))))) = N3.frac (-44204963011027330643557312354814710855565993129175710647598874361167215260193792327487628422506403604488437541324980227805612468701100697170117908093165) (220305842040632540539993909531980845836078040834582490640482286660514461375803658843657192696113616527054357514512816685747434658809674112387546882244608) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G005082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (220305842040632540539993909531980845836078040834582490640482286660514461375803658843657192696113616527054357514512816685747434658809674112387546882244608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (105050011654201765317913965955725119512595196168223614998093741731888991058255986615971180294091041816260508305794151633142201737789952331727765504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-44204963011027330643557312354814710855565993129175710647598874361167215260193792327487628422506403604488437541324980227805612468701100697170117908093165 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 220305842040632540539993909531980845836078040834582490640482286660514461375803658843657192696113616527054357514512816685747434658809674112387546882244608) * (105050011654201765317913965955725119512595196168223614998093741731888991058255986615971180294091041816260508305794151633142201737789952331727765504000000000000000000000 : Int) = (51736550455246821945090226103553113072350866085929910590222964340789490462252090332580991196524468347045715110874044848355858928871219074483626402009132803440804810543 : Int) * 220305842040632540539993909531980845836078040834582490640482286660514461375803658843657192696113616527054357514512816685747434658809674112387546882244608 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P07LogY) * q11EdgeS002G005082P07LogP6) / ((1 : Rat) - (q11EdgeS002G005082P07LogY ^ 2))))) + ((q11EdgeS002G005082P07LogK : Rat) * L2.lo)) = N3.frac (51736550455246821945090226103553113072350866085929910590222964340789490462252090332580991196524468347045715110874044848355858928871219074483626402009132803440804810543) (105050011654201765317913965955725119512595196168223614998093741731888991058255986615971180294091041816260508305794151633142201737789952331727765504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (60083411465627056510907429872358412500748556591249770174676987271049398557037361502815598008030986325560279322139859096112936725129911121560240058793984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (660917526121897621619981728595942537508234122503747471921446859981543384127410976530971578088340849581163072543538450057242303976429022337162640646733824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-67571806832340614504081681244033083414879715986690971664766575668573472148245284599577043109625922878873808944481521603252050969880 : Int) * 60083411465627056510907429872358412500748556591249770174676987271049398557037361502815598008030986325560279322139859096112936725129911121560240058793984 + (12123996104493068541331937032973789587041001456998878341920449919003103941722287192617350083951537253300135038325893538489396766759033203125 : Int) * 336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551) * (660917526121897621619981728595942537508234122503747471921446859981543384127410976530971578088340849581163072543538450057242303976429022337162640646733824 : Int) = (-132614889032815264016373089556534829951972556016612229910742647759979395882363308695744994949281629111618378804402337712573667748256535362641654993810745 : Int) * 336760010379539796398197016726998200761471083413882175176755725831918055357207900620024210154726883618015432383444961563764603603551 * 60083411465627056510907429872358412500748556591249770174676987271049398557037361502815598008030986325560279322139859096112936725129911121560240058793984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P07LogY) * q11EdgeS002G005082P07LogP6) / ((1 : Rat) - (q11EdgeS002G005082P07LogY ^ 2))))) = N3.frac (-132614889032815264016373089556534829951972556016612229910742647759979395882363308695744994949281629111618378804402337712573667748256535362641654993810745) (660917526121897621619981728595942537508234122503747471921446859981543384127410976530971578088340849581163072543538450057242303976429022337162640646733824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (660917526121897621619981728595942537508234122503747471921446859981543384127410976530971578088340849581163072543538450057242303976429022337162640646733824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899616607596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (660917526121897621619981728595942537508234122503747471921446859981543384127410976530971578088340849581163072543538450057242303976429022337162640646733824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-132614889032815264016373089556534829951972556016612229910742647759979395882363308695744994949281629111618378804402337712573667748256535362641654993810745 : Int) * 899616607596 + (1 : Int) * 660917526121897621619981728595942537508234122503747471921446859981543384127410976530971578088340849581163072543538450057242303976429022337162640646733824) * (660917526121897621619981728595942537508234122503747471921446859981543384127410976530971578088340849581163072543538450057242303976429022337162640646733824 : Int) = (-132614889032080598248154298967043652920756189168347411828145917868026883444608982122685375631930100423190298517442909426346266888963915176676115796620601 : Int) * 660917526121897621619981728595942537508234122503747471921446859981543384127410976530971578088340849581163072543538450057242303976429022337162640646733824 * 899616607596 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P07LogY) * q11EdgeS002G005082P07LogP6) / ((1 : Rat) - (q11EdgeS002G005082P07LogY ^ 2))))) + ((q11EdgeS002G005082P07LogUp - q11EdgeS002G005082P07LogDown) / q11EdgeS002G005082P07LogDown)) = N3.frac (-132614889032080598248154298967043652920756189168347411828145917868026883444608982122685375631930100423190298517442909426346266888963915176676115796620601) (660917526121897621619981728595942537508234122503747471921446859981543384127410976530971578088340849581163072543538450057242303976429022337162640646733824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G005082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (660917526121897621619981728595942537508234122503747471921446859981543384127410976530971578088340849581163072543538450057242303976429022337162640646733824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (315150034962605295953741897867175358537785588504670844994281225195666973174767959847913540882273125448781524917382454899426605213369856995183296512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-132614889032080598248154298967043652920756189168347411828145917868026883444608982122685375631930100423190298517442909426346266888963915176676115796620601 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 660917526121897621619981728595942537508234122503747471921446859981543384127410976530971578088340849581163072543538450057242303976429022337162640646733824) * (315150034962605295953741897867175358537785588504670844994281225195666973174767959847913540882273125448781524917382454899426605213369856995183296512000000000000000000000 : Int) = (155209651366217967553400101272620311653748542065284688098183035696804330021654381253823149475592406699961105486497662931494375411454834860976189832837149454756562571891 : Int) * 660917526121897621619981728595942537508234122503747471921446859981543384127410976530971578088340849581163072543538450057242303976429022337162640646733824 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P07LogY) * q11EdgeS002G005082P07LogP6) / ((1 : Rat) - (q11EdgeS002G005082P07LogY ^ 2))))) + ((q11EdgeS002G005082P07LogUp - q11EdgeS002G005082P07LogDown) / q11EdgeS002G005082P07LogDown)) + ((q11EdgeS002G005082P07LogK : Rat) * L2.hi)) = N3.frac (155209651366217967553400101272620311653748542065284688098183035696804330021654381253823149475592406699961105486497662931494375411454834860976189832837149454756562571891) (315150034962605295953741897867175358537785588504670844994281225195666973174767959847913540882273125448781524917382454899426605213369856995183296512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (105050011654201765317913965955725119512595196168223614998093741731888991058255986615971180294091041816260508305794151633142201737789952331727765504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (541503403101 : Int) * 105050011654201765317913965955725119512595196168223614998093741731888991058255986615971180294091041816260508305794151633142201737789952331727765504000000000000000000000 ≤ (51736550455246821945090226103553113072350866085929910590222964340789490462252090332580991196524468347045715110874044848355858928871219074483626402009132803440804810543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13620691364825270944959181272448071826427084282007657488985259901446429880015910456214961049661096703472303595258389316682624507837176425997337625357550899625216442368 rfl
  have hInt115 : (51736550455246821945090226103553113072350866085929910590222964340789490462252090332580991196524468347045715110874044848355858928871219074483626402009132803440804810543 : Int) * 1099511627776 < ((541503403101 : Int)+1) * 105050011654201765317913965955725119512595196168223614998093741731888991058255986615971180294091041816260508305794151633142201737789952331727765504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91429320289376494372954784683277047686168111886215957509108481830442561178240076159756219244429945112788204710535762316459577229952775905730427878642449100374783557631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P07LogY) * q11EdgeS002G005082P07LogP6) / ((1 : Rat) - (q11EdgeS002G005082P07LogY ^ 2))))) + ((q11EdgeS002G005082P07LogK : Rat) * L2.lo))) = N3.frac (541503403101) 1099511627776 := root129_rdn_cert (541503403101 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (315150034962605295953741897867175358537785588504670844994281225195666973174767959847913540882273125448781524917382454899426605213369856995183296512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((541503403103 : Int)-1) * 315150034962605295953741897867175358537785588504670844994281225195666973174767959847913540882273125448781524917382454899426605213369856995183296512000000000000000000000 < (155209651366217967553400101272620311653748542065284688098183035696804330021654381253823149475592406699961105486497662931494375411454834860976189832837149454756562571891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250730730498189087626435778805595147896902284916458115102751504669718804034314161121866896626686787279881036920616813318302842018366059966428953099178979238270432444415 rfl
  have hInt119 : (155209651366217967553400101272620311653748542065284688098183035696804330021654381253823149475592406699961105486497662931494375411454834860976189832837149454756562571891 : Int) * 1099511627776 ≤ (541503403103 : Int) * 315150034962605295953741897867175358537785588504670844994281225195666973174767959847913540882273125448781524917382454899426605213369856995183296512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64419304464416208327306119061580210640883303588212729891529720525948169140453798726046644255586338168900487996765641581123763195003797028754343412821020761729567555584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P07LogY) * q11EdgeS002G005082P07LogP6) / ((1 : Rat) - (q11EdgeS002G005082P07LogY ^ 2))))) + ((q11EdgeS002G005082P07LogUp - q11EdgeS002G005082P07LogDown) / q11EdgeS002G005082P07LogDown)) + ((q11EdgeS002G005082P07LogK : Rat) * L2.hi))) = N3.frac (541503403103) 1099511627776 := root129_rup_cert (541503403103 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G005082P07LogPositive.lo = N3.frac (541503403101) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G005082P07LogPositive.hi = N3.frac (541503403103) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (541503403101 : Int) * 1099511627776 = (541503403101 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P07LogY) * q11EdgeS002G005082P07LogP6) / ((1 : Rat) - (q11EdgeS002G005082P07LogY ^ 2))))) + ((q11EdgeS002G005082P07LogK : Rat) * L2.lo))) = q11EdgeS002G005082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (541503403103 : Int) * 1099511627776 = (541503403103 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G005082P07LogY * q11EdgeS002G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P07LogY) * q11EdgeS002G005082P07LogP6) / ((1 : Rat) - (q11EdgeS002G005082P07LogY ^ 2))))) + ((q11EdgeS002G005082P07LogUp - q11EdgeS002G005082P07LogDown) / q11EdgeS002G005082P07LogDown)) + ((q11EdgeS002G005082P07LogK : Rat) * L2.hi))) = q11EdgeS002G005082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G005082P07LogValue : QI := ⟨((541503403101 : Rat) / 1099511627776), ((541503403103 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082P07LogValue_exact : logI q11EdgeS002G005082P07LogArgument = q11EdgeS002G005082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082P07LogArgument q11EdgeS002G005082P07LogK q11EdgeS002G005082P07LogPositive q11EdgeS002G005082P07LogValue q11EdgeS002G005082P07LogK_exact q11EdgeS002G005082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P07LogArgument = N3.frac (1031586473163912076366022352627767596489) (630402614137227849766443660563250390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (630402614137227849766443660563250390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630402614137227849766443660563250390624 rfl
  have hInt7 : (0 : Int) * 630402614137227849766443660563250390625 < (1031586473163912076366022352627767596489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1031586473163912076366022352627767596488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P07LogPositive.lo = N3.frac (541503403101) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G005082P07LogPositive.hi = N3.frac (541503403103) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G005082P07LogValue.lo = N3.frac (541503403101) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G005082P07LogValue.hi = N3.frac (541503403103) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541503403101 : Int) * 1099511627776 = (541503403101 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G005082P07LogPositive.lo = q11EdgeS002G005082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (541503403103 : Int) * 1099511627776 = (541503403103 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G005082P07LogPositive.hi = q11EdgeS002G005082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082P07AtanMagnitude : Rat := ((31897508215724555683 : Rat) / 3759713126250000000)
def q11EdgeS002G005082P07AtanReduced : Rat := ((3759713126250000000 : Rat) / 31897508215724555683)
def q11EdgeS002G005082P07AtanRatio : Rat := ((3759713126250000000 : Rat) / 31897508215724555683)
def q11EdgeS002G005082P07AtanDown : Rat := ((64798922089 : Rat) / 549755813888)
def q11EdgeS002G005082P07AtanUp : Rat := ((129597844179 : Rat) / 1099511627776)
def q11EdgeS002G005082P07AtanIndex : Nat := 0
theorem q11EdgeS002G005082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082P07AtanArgument = q11EdgeS002G005082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082P07AtanArgument = N3.frac (31897508215724555683) (3759713126250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3759713126250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3759713126249999999 rfl
  have hInt5 : (0 : Int) * 3759713126250000000 ≤ (31897508215724555683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31897508215724555683 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082P07AtanMagnitude = N3.frac (31897508215724555683) (3759713126250000000) := rfl
  have hInt8 : (3759713126250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3759713126250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31897508215724555683 : Int) * 3759713126250000000 = (31897508215724555683 : Int) * 3759713126250000000 := rfl
  have hBridge11 : q11EdgeS002G005082P07AtanArgument = q11EdgeS002G005082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082P07AtanMagnitude = q11EdgeS002G005082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G005082P07AtanMagnitude = N3.frac (31897508215724555683) (3759713126250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3759713126250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3759713126249999999 rfl
  have hInt5 : (1 : Int) * 3759713126250000000 < (31897508215724555683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28137795089474555682 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3759713126250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31897508215724555683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31897508215724555683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3759713126250000000 * (31897508215724555683 : Int) = (3759713126250000000 : Int) * 1 * (31897508215724555683 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082P07AtanMagnitude) = N3.frac (3759713126250000000) (31897508215724555683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082P07AtanReduced = N3.frac (3759713126250000000) (31897508215724555683) := rfl
  have hInt14 : (31897508215724555683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31897508215724555683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3759713126250000000 : Int) * 31897508215724555683 = (3759713126250000000 : Int) * 31897508215724555683 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082P07AtanMagnitude) = q11EdgeS002G005082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082P07AtanIndex_exact : atIdx q11EdgeS002G005082P07AtanReduced = q11EdgeS002G005082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G005082P07AtanReduced = N3.frac (3759713126250000000) (31897508215724555683) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (31897508215724555683 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31897508215724555682 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3759713126250000000 : Int) * 8 < (1 : Int) * 31897508215724555683 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1819803205724555682 rfl
  have hBridge13 : q11EdgeS002G005082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082P07AtanIndex]
theorem q11EdgeS002G005082P07AtanRatio_exact : (q11EdgeS002G005082P07AtanReduced - (q11EdgeS002G005082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082P07AtanReduced * ((q11EdgeS002G005082P07AtanIndex : Rat) / 4)) = q11EdgeS002G005082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G005082P07AtanReduced = N3.frac (3759713126250000000) (31897508215724555683) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31897508215724555683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31897508215724555683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3759713126250000000 : Int) * 1 - (0 : Int) * 31897508215724555683) * (31897508215724555683 : Int) = (3759713126250000000 : Int) * 31897508215724555683 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082P07AtanReduced - ((q11EdgeS002G005082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3759713126250000000) (31897508215724555683) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31897508215724555683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3759713126250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 31897508215724555683 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082P07AtanReduced * ((q11EdgeS002G005082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082P07AtanReduced * ((q11EdgeS002G005082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31897508215724555683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31897508215724555683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3759713126250000000 : Int) * 1 * (31897508215724555683 : Int) = (3759713126250000000 : Int) * 31897508215724555683 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P07AtanReduced - ((q11EdgeS002G005082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P07AtanReduced * ((q11EdgeS002G005082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3759713126250000000) (31897508215724555683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082P07AtanRatio = N3.frac (3759713126250000000) (31897508215724555683) := rfl
  have hInt35 : (31897508215724555683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31897508215724555683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3759713126250000000 : Int) * 31897508215724555683 = (3759713126250000000 : Int) * 31897508215724555683 := rfl
  have hBridge38 : ((q11EdgeS002G005082P07AtanReduced - ((q11EdgeS002G005082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P07AtanReduced * ((q11EdgeS002G005082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082P07AtanDown_exact : rdn q11EdgeS002G005082P07AtanRatio = q11EdgeS002G005082P07AtanDown := by
  have hBridge1 : q11EdgeS002G005082P07AtanRatio = N3.frac (3759713126250000000) (31897508215724555683) := rfl
  have hInt2 : 0 < (31897508215724555683 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (129597844178 : Int) * 31897508215724555683 ≤ (3759713126250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5985517946281636426 rfl
  have hInt4 : (3759713126250000000 : Int) * 1099511627776 < ((129597844178 : Int)+1) * 31897508215724555683 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25911990269442919256 rfl
  have hBridge5 : (rdn q11EdgeS002G005082P07AtanRatio) = N3.frac (129597844178) 1099511627776 := root129_rdn_cert (129597844178 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129597844178 : Int) * 549755813888 = (64798922089 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082P07AtanRatio) = q11EdgeS002G005082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082P07AtanUp_exact : rup q11EdgeS002G005082P07AtanRatio = q11EdgeS002G005082P07AtanUp := by
  have hBridge1 : q11EdgeS002G005082P07AtanRatio = N3.frac (3759713126250000000) (31897508215724555683) := rfl
  have hInt2 : 0 < (31897508215724555683 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((129597844179 : Int)-1) * 31897508215724555683 < (3759713126250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5985517946281636425 rfl
  have hInt4 : (3759713126250000000 : Int) * 1099511627776 ≤ (129597844179 : Int) * 31897508215724555683 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25911990269442919257 rfl
  have hBridge5 : (rup q11EdgeS002G005082P07AtanRatio) = N3.frac (129597844179) 1099511627776 := root129_rup_cert (129597844179 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P07AtanUp = N3.frac (129597844179) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129597844179 : Int) * 1099511627776 = (129597844179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082P07AtanRatio) = q11EdgeS002G005082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082P07AtanH0 : Rat := ((790696200017127153892144252498503924397402182073391380047184155903197225620637670598907947730626248308735000934274571807 : Rat) / (315 * 2 ^ 390))
def q11EdgeS002G005082P07AtanH1 : Rat := ((868857233595240504122537003735698000325724177393656232729290978703156317073389340148732681482193 : Rat) / (315 * 2 ^ 312))
def q11EdgeS002G005082P07AtanH2 : Rat := ((1722164991625358184102099284984168597641046067711216313178373291461091647 : Rat) / (315 * 2 ^ 234))
def q11EdgeS002G005082P07AtanH3 : Rat := ((813312368956194432347033262806813035985133182909 : Rat) / (63 * 2 ^ 156))
def q11EdgeS002G005082P07AtanH4 : Rat := ((298795991018651236484245 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G005082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P07AtanP1 : Rat := ((4198900303896292123921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G005082P07AtanP2 : Rat := ((17630763762060374351220140467528817220414241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G005082P07AtanP3 : Rat := ((74029819318439040466278169435096764405502339841173102665325158961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G005082P07AtanP4 : Rat := ((310843830833581284491296271141198869557562173355473357732064095546987737948231635606081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G005082P07AtanP5 : Rat := ((1305202255751412075371203711125049362068117918925627238413377334739668919449229930959923002966001067593163601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G005082P07AtanP6 : Rat := ((5480414148320730157907919466947036946004404865570545188471912250046384061527674183649791138358565364074279604392501190479918599521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G005082P07AtanH6_exact : hsum (-q11EdgeS002G005082P07AtanDown ^ 2) 6 0 = q11EdgeS002G005082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64798922089 : Int) * (64798922089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07AtanDown ^ 2) = (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) := pow_two q11EdgeS002G005082P07AtanDown
  have hBridge8 : (q11EdgeS002G005082P07AtanDown ^ 2) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P07AtanDown ^ 2)) = N3.frac (-4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082P07AtanH5_exact : hsum (-q11EdgeS002G005082P07AtanDown ^ 2) 5 1 = q11EdgeS002G005082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64798922089 : Int) * (64798922089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07AtanDown ^ 2) = (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) := pow_two q11EdgeS002G005082P07AtanDown
  have hBridge8 : (q11EdgeS002G005082P07AtanDown ^ 2) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P07AtanDown ^ 2)) = N3.frac (-4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4198900303896292123921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH6)) = q11EdgeS002G005082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P07AtanDown ^ 2) 5 0 q11EdgeS002G005082P07AtanH6 q11EdgeS002G005082P07AtanH5 q11EdgeS002G005082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2a09ae4f85dc884e : q11EdgeS002G005082P07AtanH4 = N3.frac (298795991018651236484245) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanH4_exact : hsum (-q11EdgeS002G005082P07AtanDown ^ 2) 4 2 = q11EdgeS002G005082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64798922089 : Int) * (64798922089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07AtanDown ^ 2) = (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) := pow_two q11EdgeS002G005082P07AtanDown
  have hBridge8 : (q11EdgeS002G005082P07AtanDown ^ 2) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P07AtanDown ^ 2)) = N3.frac (-4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P07AtanH4 = N3.frac (298795991018651236484245) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2a09ae4f85dc884e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4198900303896292123921 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-381718209445117465811 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH5) = N3.frac (-381718209445117465811) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-381718209445117465811 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (298795991018651236484245 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH5)) = N3.frac (298795991018651236484245) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (298795991018651236484245 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (298795991018651236484245 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH5)) = q11EdgeS002G005082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P07AtanDown ^ 2) 4 1 q11EdgeS002G005082P07AtanH5 q11EdgeS002G005082P07AtanH4 q11EdgeS002G005082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b13709c2e6bafadb : q11EdgeS002G005082P07AtanH3 = N3.frac (813312368956194432347033262806813035985133182909) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanH3_exact : hsum (-q11EdgeS002G005082P07AtanDown ^ 2) 3 3 = q11EdgeS002G005082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64798922089 : Int) * (64798922089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07AtanDown ^ 2) = (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) := pow_two q11EdgeS002G005082P07AtanDown
  have hBridge8 : (q11EdgeS002G005082P07AtanDown ^ 2) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P07AtanDown ^ 2)) = N3.frac (-4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P07AtanH3 = N3.frac (813312368956194432347033262806813035985133182909) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b13709c2e6bafadb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P07AtanH4 = N3.frac (298795991018651236484245) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2a09ae4f85dc884e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4198900303896292123921 : Int) * (298795991018651236484245 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-1254614577491208448934207942299451795904124645 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH4) = N3.frac (-1254614577491208448934207942299451795904124645) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-1254614577491208448934207942299451795904124645 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (813312368956194432347033262806813035985133182909 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH4)) = N3.frac (813312368956194432347033262806813035985133182909) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (813312368956194432347033262806813035985133182909 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (813312368956194432347033262806813035985133182909 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH4)) = q11EdgeS002G005082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P07AtanDown ^ 2) 3 2 q11EdgeS002G005082P07AtanH4 q11EdgeS002G005082P07AtanH3 q11EdgeS002G005082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8bb77edd82b69af5 : q11EdgeS002G005082P07AtanH2 = N3.frac (1722164991625358184102099284984168597641046067711216313178373291461091647) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanH2_exact : hsum (-q11EdgeS002G005082P07AtanDown ^ 2) 2 4 = q11EdgeS002G005082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64798922089 : Int) * (64798922089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07AtanDown ^ 2) = (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) := pow_two q11EdgeS002G005082P07AtanDown
  have hBridge8 : (q11EdgeS002G005082P07AtanDown ^ 2) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P07AtanDown ^ 2)) = N3.frac (-4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P07AtanH2 = N3.frac (1722164991625358184102099284984168597641046067711216313178373291461091647) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8bb77edd82b69af5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P07AtanH3 = N3.frac (813312368956194432347033262806813035985133182909) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b13709c2e6bafadb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4198900303896292123921 : Int) * (813312368956194432347033262806813035985133182909 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-3415017553172778066291838461928363275326678655144219744516562587266189 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH3) = N3.frac (-3415017553172778066291838461928363275326678655144219744516562587266189) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-3415017553172778066291838461928363275326678655144219744516562587266189 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1722164991625358184102099284984168597641046067711216313178373291461091647 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH3)) = N3.frac (1722164991625358184102099284984168597641046067711216313178373291461091647) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1722164991625358184102099284984168597641046067711216313178373291461091647 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1722164991625358184102099284984168597641046067711216313178373291461091647 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH3)) = q11EdgeS002G005082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P07AtanDown ^ 2) 2 3 q11EdgeS002G005082P07AtanH3 q11EdgeS002G005082P07AtanH2 q11EdgeS002G005082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9f04ec3642a81934 : q11EdgeS002G005082P07AtanH1 = N3.frac (868857233595240504122537003735698000325724177393656232729290978703156317073389340148732681482193) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanH1_exact : hsum (-q11EdgeS002G005082P07AtanDown ^ 2) 1 5 = q11EdgeS002G005082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64798922089 : Int) * (64798922089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07AtanDown ^ 2) = (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) := pow_two q11EdgeS002G005082P07AtanDown
  have hBridge8 : (q11EdgeS002G005082P07AtanDown ^ 2) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P07AtanDown ^ 2)) = N3.frac (-4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P07AtanH1 = N3.frac (868857233595240504122537003735698000325724177393656232729290978703156317073389340148732681482193) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9f04ec3642a81934
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P07AtanH2 = N3.frac (1722164991625358184102099284984168597641046067711216313178373291461091647) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8bb77edd82b69af5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4198900303896292123921 : Int) * (1722164991625358184102099284984168597641046067711216313178373291461091647 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-7231199106695271859796117935407359179291349354189629944300305755175992328826510446622861987887 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH2) = N3.frac (-7231199106695271859796117935407359179291349354189629944300305755175992328826510446622861987887) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-7231199106695271859796117935407359179291349354189629944300305755175992328826510446622861987887 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (868857233595240504122537003735698000325724177393656232729290978703156317073389340148732681482193 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH2)) = N3.frac (868857233595240504122537003735698000325724177393656232729290978703156317073389340148732681482193) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (868857233595240504122537003735698000325724177393656232729290978703156317073389340148732681482193 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (868857233595240504122537003735698000325724177393656232729290978703156317073389340148732681482193 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH2)) = q11EdgeS002G005082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P07AtanDown ^ 2) 1 4 q11EdgeS002G005082P07AtanH2 q11EdgeS002G005082P07AtanH1 q11EdgeS002G005082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f05520bd275917eb : q11EdgeS002G005082P07AtanH0 = N3.frac (790696200017127153892144252498503924397402182073391380047184155903197225620637670598907947730626248308735000934274571807) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanH0_exact : hsum (-q11EdgeS002G005082P07AtanDown ^ 2) 0 6 = q11EdgeS002G005082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64798922089 : Int) * (64798922089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P07AtanDown ^ 2) = (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) := pow_two q11EdgeS002G005082P07AtanDown
  have hBridge8 : (q11EdgeS002G005082P07AtanDown ^ 2) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P07AtanDown ^ 2)) = N3.frac (-4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P07AtanH0 = N3.frac (790696200017127153892144252498503924397402182073391380047184155903197225620637670598907947730626248308735000934274571807) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f05520bd275917eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P07AtanH1 = N3.frac (868857233595240504122537003735698000325724177393656232729290978703156317073389340148732681482193) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9f04ec3642a81934
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4198900303896292123921 : Int) * (868857233595240504122537003735698000325724177393656232729290978703156317073389340148732681482193 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-3648244902185547027401195920391329913005361619192024778653439126396525292746095327203659967853651009926619350310838753 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH1) = N3.frac (-3648244902185547027401195920391329913005361619192024778653439126396525292746095327203659967853651009926619350310838753) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-3648244902185547027401195920391329913005361619192024778653439126396525292746095327203659967853651009926619350310838753 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (790696200017127153892144252498503924397402182073391380047184155903197225620637670598907947730626248308735000934274571807 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH1)) = N3.frac (790696200017127153892144252498503924397402182073391380047184155903197225620637670598907947730626248308735000934274571807) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (790696200017127153892144252498503924397402182073391380047184155903197225620637670598907947730626248308735000934274571807 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (790696200017127153892144252498503924397402182073391380047184155903197225620637670598907947730626248308735000934274571807 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P07AtanDown ^ 2)) * q11EdgeS002G005082P07AtanH1)) = q11EdgeS002G005082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P07AtanDown ^ 2) 0 5 q11EdgeS002G005082P07AtanH1 q11EdgeS002G005082P07AtanH0 q11EdgeS002G005082P07AtanH1_exact hBridge33
theorem q11EdgeS002G005082P07AtanP0_exact : (q11EdgeS002G005082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G005082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_40cc25bb65ad2440 : q11EdgeS002G005082P07AtanP1 = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanP1_exact : (q11EdgeS002G005082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G005082P07AtanP1 = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_40cc25bb65ad2440
  have hBridge2 : q11EdgeS002G005082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64798922089 : Int) * (64798922089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P07AtanDown ^ 2) = (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) := pow_two q11EdgeS002G005082P07AtanDown
  have hBridge10 : (q11EdgeS002G005082P07AtanDown ^ 2) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4198900303896292123921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P07AtanP0 * (q11EdgeS002G005082P07AtanDown ^ 2)) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4198900303896292123921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4198900303896292123921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P07AtanP0 * (q11EdgeS002G005082P07AtanDown ^ 2)) = q11EdgeS002G005082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P07AtanDown ^ 2) 0 q11EdgeS002G005082P07AtanP0 q11EdgeS002G005082P07AtanP1 q11EdgeS002G005082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2754653a0848f449 : q11EdgeS002G005082P07AtanP2 = N3.frac (17630763762060374351220140467528817220414241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanP2_exact : (q11EdgeS002G005082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G005082P07AtanP2 = N3.frac (17630763762060374351220140467528817220414241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2754653a0848f449
  have hBridge2 : q11EdgeS002G005082P07AtanP1 = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_40cc25bb65ad2440
  have hBridge3 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64798922089 : Int) * (64798922089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P07AtanDown ^ 2) = (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) := pow_two q11EdgeS002G005082P07AtanDown
  have hBridge10 : (q11EdgeS002G005082P07AtanDown ^ 2) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4198900303896292123921 : Int) * (4198900303896292123921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (17630763762060374351220140467528817220414241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P07AtanP1 * (q11EdgeS002G005082P07AtanDown ^ 2)) = N3.frac (17630763762060374351220140467528817220414241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17630763762060374351220140467528817220414241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (17630763762060374351220140467528817220414241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P07AtanP1 * (q11EdgeS002G005082P07AtanDown ^ 2)) = q11EdgeS002G005082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P07AtanDown ^ 2) 1 q11EdgeS002G005082P07AtanP1 q11EdgeS002G005082P07AtanP2 q11EdgeS002G005082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4f2c061fb1b31c42 : q11EdgeS002G005082P07AtanP3 = N3.frac (74029819318439040466278169435096764405502339841173102665325158961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanP3_exact : (q11EdgeS002G005082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G005082P07AtanP3 = N3.frac (74029819318439040466278169435096764405502339841173102665325158961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4f2c061fb1b31c42
  have hBridge2 : q11EdgeS002G005082P07AtanP2 = N3.frac (17630763762060374351220140467528817220414241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2754653a0848f449
  have hBridge3 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64798922089 : Int) * (64798922089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P07AtanDown ^ 2) = (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) := pow_two q11EdgeS002G005082P07AtanDown
  have hBridge10 : (q11EdgeS002G005082P07AtanDown ^ 2) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17630763762060374351220140467528817220414241 : Int) * (4198900303896292123921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (74029819318439040466278169435096764405502339841173102665325158961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P07AtanP2 * (q11EdgeS002G005082P07AtanDown ^ 2)) = N3.frac (74029819318439040466278169435096764405502339841173102665325158961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74029819318439040466278169435096764405502339841173102665325158961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (74029819318439040466278169435096764405502339841173102665325158961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P07AtanP2 * (q11EdgeS002G005082P07AtanDown ^ 2)) = q11EdgeS002G005082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P07AtanDown ^ 2) 2 q11EdgeS002G005082P07AtanP2 q11EdgeS002G005082P07AtanP3 q11EdgeS002G005082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1fe80f3f7f2fc314 : q11EdgeS002G005082P07AtanP4 = N3.frac (310843830833581284491296271141198869557562173355473357732064095546987737948231635606081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanP4_exact : (q11EdgeS002G005082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G005082P07AtanP4 = N3.frac (310843830833581284491296271141198869557562173355473357732064095546987737948231635606081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1fe80f3f7f2fc314
  have hBridge2 : q11EdgeS002G005082P07AtanP3 = N3.frac (74029819318439040466278169435096764405502339841173102665325158961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4f2c061fb1b31c42
  have hBridge3 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64798922089 : Int) * (64798922089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P07AtanDown ^ 2) = (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) := pow_two q11EdgeS002G005082P07AtanDown
  have hBridge10 : (q11EdgeS002G005082P07AtanDown ^ 2) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74029819318439040466278169435096764405502339841173102665325158961 : Int) * (4198900303896292123921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (310843830833581284491296271141198869557562173355473357732064095546987737948231635606081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P07AtanP3 * (q11EdgeS002G005082P07AtanDown ^ 2)) = N3.frac (310843830833581284491296271141198869557562173355473357732064095546987737948231635606081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310843830833581284491296271141198869557562173355473357732064095546987737948231635606081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (310843830833581284491296271141198869557562173355473357732064095546987737948231635606081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P07AtanP3 * (q11EdgeS002G005082P07AtanDown ^ 2)) = q11EdgeS002G005082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P07AtanDown ^ 2) 3 q11EdgeS002G005082P07AtanP3 q11EdgeS002G005082P07AtanP4 q11EdgeS002G005082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e16cba58692eab09 : q11EdgeS002G005082P07AtanP5 = N3.frac (1305202255751412075371203711125049362068117918925627238413377334739668919449229930959923002966001067593163601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanP5_exact : (q11EdgeS002G005082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G005082P07AtanP5 = N3.frac (1305202255751412075371203711125049362068117918925627238413377334739668919449229930959923002966001067593163601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e16cba58692eab09
  have hBridge2 : q11EdgeS002G005082P07AtanP4 = N3.frac (310843830833581284491296271141198869557562173355473357732064095546987737948231635606081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1fe80f3f7f2fc314
  have hBridge3 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64798922089 : Int) * (64798922089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P07AtanDown ^ 2) = (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) := pow_two q11EdgeS002G005082P07AtanDown
  have hBridge10 : (q11EdgeS002G005082P07AtanDown ^ 2) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (310843830833581284491296271141198869557562173355473357732064095546987737948231635606081 : Int) * (4198900303896292123921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1305202255751412075371203711125049362068117918925627238413377334739668919449229930959923002966001067593163601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P07AtanP4 * (q11EdgeS002G005082P07AtanDown ^ 2)) = N3.frac (1305202255751412075371203711125049362068117918925627238413377334739668919449229930959923002966001067593163601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1305202255751412075371203711125049362068117918925627238413377334739668919449229930959923002966001067593163601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1305202255751412075371203711125049362068117918925627238413377334739668919449229930959923002966001067593163601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P07AtanP4 * (q11EdgeS002G005082P07AtanDown ^ 2)) = q11EdgeS002G005082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P07AtanDown ^ 2) 4 q11EdgeS002G005082P07AtanP4 q11EdgeS002G005082P07AtanP5 q11EdgeS002G005082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_755a79eb70e8e3ca : q11EdgeS002G005082P07AtanP6 = N3.frac (5480414148320730157907919466947036946004404865570545188471912250046384061527674183649791138358565364074279604392501190479918599521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanP6_exact : (q11EdgeS002G005082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G005082P07AtanP6 = N3.frac (5480414148320730157907919466947036946004404865570545188471912250046384061527674183649791138358565364074279604392501190479918599521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_755a79eb70e8e3ca
  have hBridge2 : q11EdgeS002G005082P07AtanP5 = N3.frac (1305202255751412075371203711125049362068117918925627238413377334739668919449229930959923002966001067593163601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e16cba58692eab09
  have hBridge3 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64798922089 : Int) * (64798922089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4198900303896292123921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P07AtanDown ^ 2) = (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanDown) := pow_two q11EdgeS002G005082P07AtanDown
  have hBridge10 : (q11EdgeS002G005082P07AtanDown ^ 2) = N3.frac (4198900303896292123921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1305202255751412075371203711125049362068117918925627238413377334739668919449229930959923002966001067593163601 : Int) * (4198900303896292123921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5480414148320730157907919466947036946004404865570545188471912250046384061527674183649791138358565364074279604392501190479918599521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P07AtanP5 * (q11EdgeS002G005082P07AtanDown ^ 2)) = N3.frac (5480414148320730157907919466947036946004404865570545188471912250046384061527674183649791138358565364074279604392501190479918599521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5480414148320730157907919466947036946004404865570545188471912250046384061527674183649791138358565364074279604392501190479918599521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5480414148320730157907919466947036946004404865570545188471912250046384061527674183649791138358565364074279604392501190479918599521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P07AtanP5 * (q11EdgeS002G005082P07AtanDown ^ 2)) = q11EdgeS002G005082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P07AtanDown ^ 2) 5 q11EdgeS002G005082P07AtanP5 q11EdgeS002G005082P07AtanP6 q11EdgeS002G005082P07AtanP5_exact hBridge19
def q11EdgeS002G005082P07AtanSeries : QI := ⟨((201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021 : Rat) / (4095 * 2 ^ 507)), ((201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS002G005082P07AtanShifted : QI := ⟨((201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021 : Rat) / (4095 * 2 ^ 507)), ((201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS002G005082P07AtanPositive : QI := ⟨((47566105937179090694492528465584188550212447356490835421120101557173438655213594343532115087235312952176999648572061368615138902581933760413885261681922389537916525506361 : Rat) / (78105926513671875 * 2 ^ 507)), ((47566105937213122026822196173875083472595463500720409556021208344494428499225968765113226591710060227794726237442873482428309011873439921933441664397052986997979761840327 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS002G005082P07AtanValue : QI := ⟨((199763274459 : Rat) / 137438953472), ((799053097837 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_be61371e5e2c5b11 : q11EdgeS002G005082P07AtanSeries.lo = N3.frac (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a053b0aa6d58f537 : q11EdgeS002G005082P07AtanSeries.hi = N3.frac (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanSeries_exact : atser q11EdgeS002G005082P07AtanRatio = q11EdgeS002G005082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082P07AtanRatio q11EdgeS002G005082P07AtanDown q11EdgeS002G005082P07AtanUp q11EdgeS002G005082P07AtanH0 q11EdgeS002G005082P07AtanP6 q11EdgeS002G005082P07AtanSeries
    q11EdgeS002G005082P07AtanDown_exact q11EdgeS002G005082P07AtanUp_exact q11EdgeS002G005082P07AtanH0_exact q11EdgeS002G005082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P07AtanDown = N3.frac (64798922089) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G005082P07AtanUp = N3.frac (129597844179) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082P07AtanH0 = N3.frac (790696200017127153892144252498503924397402182073391380047184155903197225620637670598907947730626248308735000934274571807) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f05520bd275917eb
  have hBridge7 : q11EdgeS002G005082P07AtanP6 = N3.frac (5480414148320730157907919466947036946004404865570545188471912250046384061527674183649791138358565364074279604392501190479918599521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_755a79eb70e8e3ca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (64798922089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64798922089 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (64798922089 : Int) * (790696200017127153892144252498503924397402182073391380047184155903197225620637670598907947730626248308735000934274571807 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (51236261460978182910663368526799699386088010270172280515681675262206506448992655087637082073479734623336087343687400188255628944823 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanH0) = N3.frac (51236261460978182910663368526799699386088010270172280515681675262206506448992655087637082073479734623336087343687400188255628944823) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (64798922089 : Int) * (5480414148320730157907919466947036946004404865570545188471912250046384061527674183649791138358565364074279604392501190479918599521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (355124929412488283685867940774787457753543930734918276201045262855600327439103141743699493635619296372463163693831426817747993849423271719369 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanP6) = N3.frac (355124929412488283685867940774787457753543930734918276201045262855600327439103141743699493635619296372463163693831426817747993849423271719369) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (355124929412488283685867940774787457753543930734918276201045262855600327439103141743699493635619296372463163693831426817747993849423271719369 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (355124929412488283685867940774787457753543930734918276201045262855600327439103141743699493635619296372463163693831426817747993849423271719369 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanP6) / (13 : Rat)) = N3.frac (355124929412488283685867940774787457753543930734918276201045262855600327439103141743699493635619296372463163693831426817747993849423271719369) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((51236261460978182910663368526799699386088010270172280515681675262206506448992655087637082073479734623336087343687400188255628944823 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (355124929412488283685867940774787457753543930734918276201045262855600327439103141743699493635619296372463163693831426817747993849423271719369 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanH0) - ((q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanP6) / (13 : Rat))) = N3.frac (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((51236261460978182910663368526799699386088010270172280515681675262206506448992655087637082073479734623336087343687400188255628944823 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (355124929412488283685867940774787457753543930734918276201045262855600327439103141743699493635619296372463163693831426817747993849423271719369 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (201307727987394948445653196751007967672121465217702659103436862131078644120787286607698794742908933347328583936787634431295684261533491156715960379400913491 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanH0) + ((q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanP6) / (13 : Rat))) = N3.frac (201307727987394948445653196751007967672121465217702659103436862131078644120787286607698794742908933347328583936787634431295684261533491156715960379400913491) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((129597844179 : Int) * 549755813888 - (64798922089 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G005082P07AtanUp - q11EdgeS002G005082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((201307727987394948445653196751007967672121465217702659103436862131078644120787286607698794742908933347328583936787634431295684261533491156715960379400913491 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanH0) + ((q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P07AtanUp - q11EdgeS002G005082P07AtanDown)) = N3.frac (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082P07AtanSeries.lo = N3.frac (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be61371e5e2c5b11
  have hBridge52 : q11EdgeS002G005082P07AtanSeries.hi = N3.frac (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a053b0aa6d58f537
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanH0) - ((q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanP6) / (13 : Rat))) = q11EdgeS002G005082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanH0) + ((q11EdgeS002G005082P07AtanDown * q11EdgeS002G005082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P07AtanUp - q11EdgeS002G005082P07AtanDown)) = q11EdgeS002G005082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b596cbffb90e0dd5 : q11EdgeS002G005082P07AtanShifted.lo = N3.frac (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71c5d8bcf40e907f : q11EdgeS002G005082P07AtanShifted.hi = N3.frac (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanShifted_exact : atanS q11EdgeS002G005082P07AtanReduced = q11EdgeS002G005082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082P07AtanReduced q11EdgeS002G005082P07AtanRatio q11EdgeS002G005082P07AtanIndex q11EdgeS002G005082P07AtanSeries q11EdgeS002G005082P07AtanShifted
    q11EdgeS002G005082P07AtanIndex_exact q11EdgeS002G005082P07AtanRatio_exact q11EdgeS002G005082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P07AtanSeries.lo = N3.frac (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be61371e5e2c5b11
  have hBridge5 : q11EdgeS002G005082P07AtanSeries.hi = N3.frac (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a053b0aa6d58f537
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082P07AtanSeries.lo) = N3.frac (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082P07AtanSeries.hi) = N3.frac (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082P07AtanShifted.lo = N3.frac (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b596cbffb90e0dd5
  have hBridge17 : q11EdgeS002G005082P07AtanShifted.hi = N3.frac (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71c5d8bcf40e907f
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082P07AtanSeries.lo) = q11EdgeS002G005082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082P07AtanSeries.hi) = q11EdgeS002G005082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_88367828fc7b6ab6 : q11EdgeS002G005082P07AtanPositive.lo = N3.frac (47566105937179090694492528465584188550212447356490835421120101557173438655213594343532115087235312952176999648572061368615138902581933760413885261681922389537916525506361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2625f62a6dd75ad : q11EdgeS002G005082P07AtanPositive.hi = N3.frac (47566105937213122026822196173875083472595463500720409556021208344494428499225968765113226591710060227794726237442873482428309011873439921933441664397052986997979761840327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P07AtanPositive_exact : atanP q11EdgeS002G005082P07AtanMagnitude = q11EdgeS002G005082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082P07AtanMagnitude q11EdgeS002G005082P07AtanReduced q11EdgeS002G005082P07AtanShifted q11EdgeS002G005082P07AtanPositive
    q11EdgeS002G005082P07AtanReduced_exact q11EdgeS002G005082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P07AtanMagnitude = N3.frac (31897508215724555683) (3759713126250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3759713126250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3759713126249999999 rfl
  have hInt7 : (1 : Int) * 3759713126250000000 < (31897508215724555683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28137795089474555682 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082P07AtanShifted.lo = N3.frac (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b596cbffb90e0dd5
  have hBridge24 : q11EdgeS002G005082P07AtanShifted.hi = N3.frac (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71c5d8bcf40e907f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (201307727988955441647990109371553333963137458384455650972847635673897033738666424458097591155798661556806733304695287175795459666899318727566385858933293651 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (47566105937179090694492528465584188550212447356490835421120101557173438655213594343532115087235312952176999648572061368615138902581933760413885261681922389537916525506361 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P07AtanShifted.hi) = N3.frac (47566105937179090694492528465584188550212447356490835421120101557173438655213594343532115087235312952176999648572061368615138902581933760413885261681922389537916525506361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (201307727987171219740123329132285870869433349119317926427073863617071985605188258401412159763610402666338143780072982638168570462638309920590823718217711021 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (47566105937213122026822196173875083472595463500720409556021208344494428499225968765113226591710060227794726237442873482428309011873439921933441664397052986997979761840327 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P07AtanShifted.lo) = N3.frac (47566105937213122026822196173875083472595463500720409556021208344494428499225968765113226591710060227794726237442873482428309011873439921933441664397052986997979761840327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082P07AtanPositive.lo = N3.frac (47566105937179090694492528465584188550212447356490835421120101557173438655213594343532115087235312952176999648572061368615138902581933760413885261681922389537916525506361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88367828fc7b6ab6
  have hBridge46 : q11EdgeS002G005082P07AtanPositive.hi = N3.frac (47566105937213122026822196173875083472595463500720409556021208344494428499225968765113226591710060227794726237442873482428309011873439921933441664397052986997979761840327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2625f62a6dd75ad
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (47566105937179090694492528465584188550212447356490835421120101557173438655213594343532115087235312952176999648572061368615138902581933760413885261681922389537916525506361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (47566105937179090694492528465584188550212447356490835421120101557173438655213594343532115087235312952176999648572061368615138902581933760413885261681922389537916525506361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P07AtanShifted.hi) = q11EdgeS002G005082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (47566105937213122026822196173875083472595463500720409556021208344494428499225968765113226591710060227794726237442873482428309011873439921933441664397052986997979761840327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (47566105937213122026822196173875083472595463500720409556021208344494428499225968765113226591710060227794726237442873482428309011873439921933441664397052986997979761840327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P07AtanShifted.lo) = q11EdgeS002G005082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082P07AtanValue_exact : atanI q11EdgeS002G005082P07AtanArgument = q11EdgeS002G005082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082P07AtanArgument q11EdgeS002G005082P07AtanMagnitude q11EdgeS002G005082P07AtanPositive q11EdgeS002G005082P07AtanValue
    q11EdgeS002G005082P07AtanMagnitude_exact q11EdgeS002G005082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P07AtanArgument = N3.frac (31897508215724555683) (3759713126250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3759713126250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3759713126249999999 rfl
  have hInt7 : (0 : Int) * 3759713126250000000 ≤ (31897508215724555683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31897508215724555683 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P07AtanPositive.lo = N3.frac (47566105937179090694492528465584188550212447356490835421120101557173438655213594343532115087235312952176999648572061368615138902581933760413885261681922389537916525506361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88367828fc7b6ab6
  have hBridge10 : q11EdgeS002G005082P07AtanPositive.hi = N3.frac (47566105937213122026822196173875083472595463500720409556021208344494428499225968765113226591710060227794726237442873482428309011873439921933441664397052986997979761840327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2625f62a6dd75ad
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1598106195672 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (47566105937179090694492528465584188550212447356490835421120101557173438655213594343532115087235312952176999648572061368615138902581933760413885261681922389537916525506361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10803314232298248719095734898662794665404187019639290392876099732915443043304474473024914964654379180102681472218742117843523861671283435891695164703751431109205752283136 rfl
  have hInt13 : (47566105937179090694492528465584188550212447356490835421120101557173438655213594343532115087235312952176999648572061368615138902581933760413885261681922389537916525506361 : Int) * 1099511627776 < ((1598106195672 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21922600170374361040923825180704926351019517029546135175810614506229253969090892475820277974980819851960016212113187791294036356969831516631206008339448568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS002G005082P07AtanPositive.lo) = N3.frac (1598106195672) 1099511627776 := root129_rdn_cert (1598106195672 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1598106195674 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (47566105937213122026822196173875083472595463500720409556021208344494428499225968765113226591710060227794726237442873482428309011873439921933441664397052986997979761840327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15495245434804595159181581848418331327326729474836801335492767095380873390343481424569406925687057797902536821664853422597725386131202490125023229398091564562749170122751 rfl
  have hInt17 : (47566105937213122026822196173875083472595463500720409556021208344494428499225968765113226591710060227794726237442873482428309011873439921933441664397052986997979761840327 : Int) * 1099511627776 ≤ (1598106195674 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17230668967868014600837978230949389689096974574348624233193947143763823622051885524275786013948141234160160862667076486539834832509912462397877943645108435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS002G005082P07AtanPositive.hi) = N3.frac (1598106195674) 1099511627776 := root129_rup_cert (1598106195674 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082P07AtanValue.lo = N3.frac (199763274459) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G005082P07AtanValue.hi = N3.frac (799053097837) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1598106195672 : Int) * 137438953472 = (199763274459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082P07AtanPositive.lo) = q11EdgeS002G005082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1598106195674 : Int) * 549755813888 = (799053097837 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082P07AtanPositive.hi) = q11EdgeS002G005082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082P07 : EV := ⟨⟨((-203392368325 : Rat) / 274877906944), ((-813569473297 : Rat) / 1099511627776)⟩, ⟨((541503403101 : Rat) / 2199023255552), ((541503403103 : Rat) / 2199023255552)⟩, ⟨((199763274459 : Rat) / 137438953472), ((799053097837 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G005082P07AtU_exact : edge q11EdgeS002G005082P07U q11EdgeS002G005082Y = q11EdgeS002G005082P07 := by
  refine q11Edge082_exact q11EdgeS002G005082P07U q11EdgeS002G005082Y q11EdgeS002G005082P07LogArgument q11EdgeS002G005082P07AtanArgument q11EdgeS002G005082P07LogValue q11EdgeS002G005082P07AtanValue q11EdgeS002G005082P07
    q11EdgeS002G005082P07LogArgument_exact q11EdgeS002G005082P07AtanArgument_exact q11EdgeS002G005082P07LogValue_exact q11EdgeS002G005082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P07U = N3.frac (31897508215724555683) (25107819780642600625) := rfl
  have hBridge5 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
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
  have hInt17 : 0 < (25107819780642600625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107819780642600624 rfl
  have hInt18 : (0 : Int) * 25107819780642600625 ≤ (31897508215724555683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31897508215724555683 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082P07LogValue.lo = N3.frac (541503403101) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G005082P07LogValue.hi = N3.frac (541503403103) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (541503403101 : Int) * (2199023255552 : Int) = (541503403101 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.lo) = N3.frac (541503403101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (541503403103 : Int) * (2199023255552 : Int) = (541503403103 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.hi) = N3.frac (541503403103) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082P07AtanValue.lo = N3.frac (199763274459) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G005082P07AtanValue.hi = N3.frac (799053097837) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((541503403101 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1657519852451 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1657519852451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25107819780642600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31897508215724555683 : Int) * (-1657519852451 : Int) * (55212679593841594136967249920000 : Int) = (-52870753111282325813743693529033 : Int) * 25107819780642600625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.lo) - (1 : Rat))) = N3.frac (-52870753111282325813743693529033) (55212679593841594136967249920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (43134905932688745419505664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (199763274459 : Int) * (43134905932688745419505664 : Int) = (9388157564077295843109375 : Int) * 40172511649028161 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082P07AtanValue.lo) = N3.frac (9388157564077295843109375) (43134905932688745419505664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (43134905932688745419505664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-52870753111282325813743693529033 : Int) * 43134905932688745419505664 + (9388157564077295843109375 : Int) * 55212679593841594136967249920000) * (55212679593841594136967249920000 : Int) = (-40853911429263387134563693529033 : Int) * 55212679593841594136967249920000 * 43134905932688745419505664 := rfl
  have hBridge57 : ((q11EdgeS002G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P07AtanValue.lo)) = N3.frac (-40853911429263387134563693529033) (55212679593841594136967249920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((541503403103 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1657519852449 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1657519852449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25107819780642600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31897508215724555683 : Int) * (-1657519852449 : Int) * (55212679593841594136967249920000 : Int) = (-52870753111218530797312244417667 : Int) * 25107819780642600625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.hi) - (1 : Rat))) = N3.frac (-52870753111218530797312244417667) (55212679593841594136967249920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (799053097837 : Int) * (172539623730754981678022656 : Int) = (37552630256356179786515625 : Int) * 40172511649028161 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082P07AtanValue.hi) = N3.frac (37552630256356179786515625) (172539623730754981678022656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52870753111218530797312244417667 : Int) * 172539623730754981678022656 + (37552630256356179786515625 : Int) * 55212679593841594136967249920000) * (55212679593841594136967249920000 : Int) = (-40853911429184553265627244417667 : Int) * 55212679593841594136967249920000 * 172539623730754981678022656 := rfl
  have hBridge77 : ((q11EdgeS002G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P07AtanValue.hi)) = N3.frac (-40853911429184553265627244417667) (55212679593841594136967249920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55212679593841594136967249920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-813569473300 : Int) * 55212679593841594136967249920000 ≤ (-40853911429263387134563693529033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37446196681430553105995390779392 rfl
  have hInt80 : (-40853911429263387134563693529033 : Int) * 1099511627776 < ((-813569473300 : Int)+1) * 55212679593841594136967249920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17766482912411041030971859140607 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P07AtanValue.lo))) = N3.frac (-813569473300) 1099511627776 := root129_rdn_cert (-813569473300 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55212679593841594136967249920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-813569473297 : Int)-1) * 55212679593841594136967249920000 < (-40853911429184553265627244417667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13699593051942369167480253841407 rfl
  have hInt84 : (-40853911429184553265627244417667 : Int) * 1099511627776 ≤ (-813569473297 : Int) * 55212679593841594136967249920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41513086541899224969486996078592 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P07AtanValue.hi))) = N3.frac (-813569473297) 1099511627776 := root129_rup_cert (-813569473297 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082P07.g.lo = N3.frac (-203392368325) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-813569473300 : Int) * 274877906944 = (-203392368325 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P07AtanValue.lo))) = q11EdgeS002G005082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082P07.g.hi = N3.frac (-813569473297) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-813569473297 : Int) * 1099511627776 = (-813569473297 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P07AtanValue.hi))) = q11EdgeS002G005082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082P07.l.lo = N3.frac (541503403101) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (541503403101 : Int) * 2199023255552 = (541503403101 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.lo) = q11EdgeS002G005082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082P07.l.hi = N3.frac (541503403103) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (541503403103 : Int) * 2199023255552 = (541503403103 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P07LogValue.hi) = q11EdgeS002G005082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082P07.a.lo = N3.frac (199763274459) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (199763274459 : Int) * 137438953472 = (199763274459 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G005082P07AtanValue.lo = q11EdgeS002G005082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082P07.a.hi = N3.frac (799053097837) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (799053097837 : Int) * 549755813888 = (799053097837 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G005082P07AtanValue.hi = q11EdgeS002G005082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082P07_exact : edge (q11EdgeS002G005082X - pinnedEdge 7) q11EdgeS002G005082Y = q11EdgeS002G005082P07 := by
  rw [q11EdgeS002G005082P07U_exact]
  exact q11EdgeS002G005082P07AtU_exact

end Li2Lean.P0.Q11Data
end
