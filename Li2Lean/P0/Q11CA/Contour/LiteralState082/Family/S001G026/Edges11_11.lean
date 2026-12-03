/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G026.Coordinates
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
def q11EdgeS001G026082F02U : Rat := ((24562618063049837590981 : Rat) / 5013030071942223845000)
def q11EdgeS001G026082F02LogArgument : Rat := ((603663861112623235721717616765080789452542361 : Rat) / 25130470502197057979084271764086584025000000)
def q11EdgeS001G026082F02AtanArgument : Rat := ((24562618063049837590981 : Rat) / 584512618650000000000)
theorem q11EdgeS001G026082F02U_exact : q11EdgeS001G026082X + frequencyEdge 2 = q11EdgeS001G026082F02U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 2 + (5 : Int) * 5013030071942223845000) * (5013030071942223845000 : Int) = (24562618063049837590981 : Int) * 5013030071942223845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G026082X + frequencyEdge 2) = N3.frac (24562618063049837590981) (5013030071942223845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082F02U = N3.frac (24562618063049837590981) (5013030071942223845000) := rfl
  have hInt9 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24562618063049837590981 : Int) * 5013030071942223845000 = (24562618063049837590981 : Int) * 5013030071942223845000 := rfl
  have hBridge12 : (q11EdgeS001G026082X + frequencyEdge 2) = q11EdgeS001G026082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082F02LogArgument_exact : q11EdgeS001G026082F02U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082F02LogArgument := by
  have hBridge1 : q11EdgeS001G026082F02U = N3.frac (24562618063049837590981) (5013030071942223845000) := rfl
  have hInt2 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24562618063049837590981 : Int) * (24562618063049837590981 : Int) * (25130470502197057979084271764086584025000000 : Int) = (603322206111262155393895116765080789452542361 : Int) * 5013030071942223845000 * 5013030071942223845000 := rfl
  have hBridge6 : (q11EdgeS001G026082F02U * q11EdgeS001G026082F02U) = N3.frac (603322206111262155393895116765080789452542361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02U ^ 2) = (q11EdgeS001G026082F02U * q11EdgeS001G026082F02U) := pow_two q11EdgeS001G026082F02U
  have hBridge8 : (q11EdgeS001G026082F02U ^ 2) = N3.frac (603322206111262155393895116765080789452542361) (25130470502197057979084271764086584025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt10 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116902523730000000 : Int) * (116902523730000000 : Int) * (1005218820087882319163370870563463361 : Int) = (13666200054443213112900000000000000 : Int) * 1002606014388444769 * 1002606014388444769 := rfl
  have hBridge14 : (q11EdgeS001G026082Y * q11EdgeS001G026082Y) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G026082Y ^ 2) = (q11EdgeS001G026082Y * q11EdgeS001G026082Y) := pow_two q11EdgeS001G026082Y
  have hBridge16 : (q11EdgeS001G026082Y ^ 2) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := hBridge15.trans hBridge14
  have hInt17 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((603322206111262155393895116765080789452542361 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 25130470502197057979084271764086584025000000) * (25130470502197057979084271764086584025000000 : Int) = (603663861112623235721717616765080789452542361 : Int) * 25130470502197057979084271764086584025000000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082F02U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (603663861112623235721717616765080789452542361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082F02LogArgument = N3.frac (603663861112623235721717616765080789452542361) (25130470502197057979084271764086584025000000) := rfl
  have hInt23 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (603663861112623235721717616765080789452542361 : Int) * 25130470502197057979084271764086584025000000 = (603663861112623235721717616765080789452542361 : Int) * 25130470502197057979084271764086584025000000 := rfl
  have hBridge26 : ((q11EdgeS001G026082F02U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082F02AtanArgument_exact : q11EdgeS001G026082F02U / q11EdgeS001G026082Y = q11EdgeS001G026082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G026082F02U = N3.frac (24562618063049837590981) (5013030071942223845000) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24562618063049837590981 : Int) * 1002606014388444769 * (584512618650000000000 : Int) = (24562618063049837590981 : Int) * 5013030071942223845000 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082F02U / q11EdgeS001G026082Y) = N3.frac (24562618063049837590981) (584512618650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082F02AtanArgument = N3.frac (24562618063049837590981) (584512618650000000000) := rfl
  have hInt10 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24562618063049837590981 : Int) * 584512618650000000000 = (24562618063049837590981 : Int) * 584512618650000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082F02U / q11EdgeS001G026082Y) = q11EdgeS001G026082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082F02LogK : Int := 5
def q11EdgeS001G026082F02LogDown : Rat := ((206340469513 : Rat) / 274877906944)
def q11EdgeS001G026082F02LogUp : Rat := ((825361878053 : Rat) / 1099511627776)
def q11EdgeS001G026082F02LogY : Rat := ((-68537437431 : Rat) / 481218376457)
theorem q11EdgeS001G026082F02LogK_exact : logRed q11EdgeS001G026082F02LogArgument = q11EdgeS001G026082F02LogK := by
  have hBridge1 : q11EdgeS001G026082F02LogArgument = N3.frac (603663861112623235721717616765080789452542361) (25130470502197057979084271764086584025000000) := rfl
  have hInt2 : (25130470502197057979084271764086584025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7120947193899457976078847399103955808131241 : Int) * 603663861112623235721717616765080789452542361 + (-171053640936512979148419169307885132232809432 : Int) * 25130470502197057979084271764086584025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082F02LogArgument.num = (603663861112623235721717616765080789452542361 : Int) ∧ q11EdgeS001G026082F02LogArgument.den = (25130470502197057979084271764086584025000000 : Nat) := N3.canonical hInt2 (7120947193899457976078847399103955808131241) (-171053640936512979148419169307885132232809432) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 603663861112623235721717616765080789452542361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (603663861112623235721717616765080789452542361 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 603663861112623235721717616765080789452542361 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25130470502197057979084271764086584025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25130470502197057979084271764086584025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25130470502197057979084271764086584025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402087528035152927665348348225385344400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (603663861112623235721717616765080789452542361 : Int) * 1 * (402087528035152927665348348225385344400000000 : Int) = (603663861112623235721717616765080789452542361 : Int) * 25130470502197057979084271764086584025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082F02LogArgument / pow2z (4 : Int)) = N3.frac (603663861112623235721717616765080789452542361) (402087528035152927665348348225385344400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (402087528035152927665348348225385344400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402087528035152927665348348225385344399999999 rfl
  have hInt41 : (4 : Int) * 402087528035152927665348348225385344400000000 < (603663861112623235721717616765080789452542361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202641471197257996503759457393700990757627082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G026082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G026082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 603663861112623235721717616765080789452542361 : Int) - (Nat.log2 25130470502197057979084271764086584025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G026082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G026082F02LogDown_exact : rdn (q11EdgeS001G026082F02LogArgument / pow2z q11EdgeS001G026082F02LogK) = q11EdgeS001G026082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G026082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G026082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F02LogArgument = N3.frac (603663861112623235721717616765080789452542361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804175056070305855330696696450770688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (603663861112623235721717616765080789452542361 : Int) * 1 * (804175056070305855330696696450770688800000000 : Int) = (603663861112623235721717616765080789452542361 : Int) * 25130470502197057979084271764086584025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F02LogArgument / pow2z q11EdgeS001G026082F02LogK) = N3.frac (603663861112623235721717616765080789452542361) (804175056070305855330696696450770688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804175056070305855330696696450770688800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825361878052 : Int) * 804175056070305855330696696450770688800000000 ≤ (603663861112623235721717616765080789452542361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725516663989846055789067736350341027104219136 rfl
  have hInt18 : (603663861112623235721717616765080789452542361 : Int) * 1099511627776 < ((825361878052 : Int)+1) * 804175056070305855330696696450770688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78658392080459799541628960100429661695780863 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082F02LogArgument / pow2z q11EdgeS001G026082F02LogK)) = N3.frac (825361878052) 1099511627776 := root129_rdn_cert (825361878052 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082F02LogDown = N3.frac (206340469513) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825361878052 : Int) * 274877906944 = (206340469513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082F02LogArgument / pow2z q11EdgeS001G026082F02LogK)) = q11EdgeS001G026082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082F02LogUp_exact : rup (q11EdgeS001G026082F02LogArgument / pow2z q11EdgeS001G026082F02LogK) = q11EdgeS001G026082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G026082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G026082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F02LogArgument = N3.frac (603663861112623235721717616765080789452542361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804175056070305855330696696450770688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (603663861112623235721717616765080789452542361 : Int) * 1 * (804175056070305855330696696450770688800000000 : Int) = (603663861112623235721717616765080789452542361 : Int) * 25130470502197057979084271764086584025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F02LogArgument / pow2z q11EdgeS001G026082F02LogK) = N3.frac (603663861112623235721717616765080789452542361) (804175056070305855330696696450770688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804175056070305855330696696450770688800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825361878053 : Int)-1) * 804175056070305855330696696450770688800000000 < (603663861112623235721717616765080789452542361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725516663989846055789067736350341027104219135 rfl
  have hInt18 : (603663861112623235721717616765080789452542361 : Int) * 1099511627776 ≤ (825361878053 : Int) * 804175056070305855330696696450770688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78658392080459799541628960100429661695780864 rfl
  have hBridge19 : (rup (q11EdgeS001G026082F02LogArgument / pow2z q11EdgeS001G026082F02LogK)) = N3.frac (825361878053) 1099511627776 := root129_rup_cert (825361878053 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082F02LogUp = N3.frac (825361878053) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825361878053 : Int) * 1099511627776 = (825361878053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082F02LogArgument / pow2z q11EdgeS001G026082F02LogK)) = q11EdgeS001G026082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082F02LogY_exact : logCoordinate q11EdgeS001G026082F02LogDown = q11EdgeS001G026082F02LogY := by
  have hBridge1 : q11EdgeS001G026082F02LogDown = N3.frac (206340469513) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206340469513 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68537437431 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082F02LogDown - (1 : Rat)) = N3.frac (-68537437431) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206340469513 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481218376457 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082F02LogDown + (1 : Rat)) = N3.frac (481218376457) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68537437431 : Int) * 274877906944 * (481218376457 : Int) = (-68537437431 : Int) * 274877906944 * (481218376457 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082F02LogDown - (1 : Rat)) / (q11EdgeS001G026082F02LogDown + (1 : Rat))) = N3.frac (-68537437431) (481218376457) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082F02LogDown = ((q11EdgeS001G026082F02LogDown - (1 : Rat)) / (q11EdgeS001G026082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082F02LogDown = N3.frac (-68537437431) (481218376457) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt23 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68537437431 : Int) * 481218376457 = (-68537437431 : Int) * 481218376457 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082F02LogDown = q11EdgeS001G026082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082F02LogH0 : Rat := ((36876304499963386024929997216889973581798846823814414871910494243392776041218549921792058388043951396544875982932378324 : Rat) / 36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695)
def q11EdgeS001G026082F02LogH1 : Rat := ((160114637140902432414035577240424598901509062752044046794126275232000797610661494747226269130967 : Rat) / 474484000344938533299360819059227749725853373852278657904411328228957450084020491115564123944165)
def q11EdgeS001G026082F02LogH2 : Rat := ((138609434445666366202697660668959627243088281708228505924631328884053664 : Rat) / 682992462357558532362586437050021143239193926428395847895573097360682695)
def q11EdgeS001G026082F02LogH3 : Rat := ((85619721336141912605477973125878270021145885425 : Rat) / 589877049550402713201612844869081184160857144811)
def q11EdgeS001G026082F02LogH4 : Rat := ((2589558807205494849519188 : Rat) / 22925541458151186215412051)
def q11EdgeS001G026082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082F02LogP1 : Rat := ((4697380329608239879761 : Rat) / 231571125839910971872849)
def q11EdgeS001G026082F02LogP2 : Rat := ((22065381960990416334375248994069675737417121 : Rat) / 53625186322763883018328440442643744014623376801)
def q11EdgeS001G026082F02LogP3 : Rat := ((103649491188848872317447930352913664283559129225795657685742788081 : Rat) / 12418044770137427861137935219091293513439889571425379052646783588376049)
def q11EdgeS001G026082F02LogP4 : Rat := ((486881081084401271035806818563903645021135041193467446756057648335637167595360343928641 : Rat) / 2875660608151142626056732236722592422580929538498658532754008049872469394448609037064024993601)
def q11EdgeS001G026082F02LogP5 : Rat := ((2287065613144261009522878324753647722822611227497243471453018480635393794265774283826597394195513208204134801 : Rat) / 665919964563043164120106001856533604257208392154134095641026929559893651166538516980331229191195542060981848210639249)
def q11EdgeS001G026082F02LogP6 : Rat := ((10743217023707260018918833375737654572409370137335871893072054044645692426974903947106221568168918010297019103765499839103275662561 : Rat) / 154207835913137523564531331809087830739465882590849140274277840050885914770966480380413167649349960389412110646333410896443694387109036850401)
theorem q11EdgeS001G026082F02LogH6_exact : hsum (q11EdgeS001G026082F02LogY ^ 2) 6 0 = q11EdgeS001G026082F02LogH6 := by
  have hBridge1 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt2 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge6 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge8 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082F02LogH5_exact : hsum (q11EdgeS001G026082F02LogY ^ 2) 5 1 = q11EdgeS001G026082F02LogH5 := by
  have hBridge1 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt2 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge6 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge8 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4697380329608239879761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231571125839910971872849 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH6)) = q11EdgeS001G026082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F02LogY ^ 2) 5 0 q11EdgeS001G026082F02LogH6 q11EdgeS001G026082F02LogH5 q11EdgeS001G026082F02LogH6_exact hBridge32
theorem q11EdgeS001G026082F02LogH4_exact : hsum (q11EdgeS001G026082F02LogY ^ 2) 4 2 = q11EdgeS001G026082F02LogH4 := by
  have hBridge1 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt2 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge6 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge8 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F02LogH4 = N3.frac (2589558807205494849519188) (22925541458151186215412051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2547282384239020690601339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4697380329608239879761 : Int) * (1 : Int) * (2547282384239020690601339 : Int) = (4697380329608239879761 : Int) * 231571125839910971872849 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH5) = N3.frac (4697380329608239879761) (2547282384239020690601339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2547282384239020690601339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22925541458151186215412051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2547282384239020690601339 + (4697380329608239879761 : Int) * 9) * (22925541458151186215412051 : Int) = (2589558807205494849519188 : Int) * 9 * 2547282384239020690601339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH5)) = N3.frac (2589558807205494849519188) (22925541458151186215412051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22925541458151186215412051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22925541458151186215412051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2589558807205494849519188 : Int) * 22925541458151186215412051 = (2589558807205494849519188 : Int) * 22925541458151186215412051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH5)) = q11EdgeS001G026082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F02LogY ^ 2) 4 1 q11EdgeS001G026082F02LogH5 q11EdgeS001G026082F02LogH4 q11EdgeS001G026082F02LogH5_exact hBridge32
theorem q11EdgeS001G026082F02LogH3_exact : hsum (q11EdgeS001G026082F02LogY ^ 2) 3 3 = q11EdgeS001G026082F02LogH3 := by
  have hBridge1 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt2 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge6 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge8 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F02LogH3 = N3.frac (85619721336141912605477973125878270021145885425) (589877049550402713201612844869081184160857144811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F02LogH4 = N3.frac (2589558807205494849519188) (22925541458151186215412051) := rfl
  have hInt19 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22925541458151186215412051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (589877049550402713201612844869081184160857144811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4697380329608239879761 : Int) * (2589558807205494849519188 : Int) * (589877049550402713201612844869081184160857144811 : Int) = (1351571400370096433818995287438100855309150452 : Int) * 231571125839910971872849 * 22925541458151186215412051 := rfl
  have hBridge23 : ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH4) = N3.frac (1351571400370096433818995287438100855309150452) (589877049550402713201612844869081184160857144811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (589877049550402713201612844869081184160857144811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (589877049550402713201612844869081184160857144811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 589877049550402713201612844869081184160857144811 + (1351571400370096433818995287438100855309150452 : Int) * 7) * (589877049550402713201612844869081184160857144811 : Int) = (85619721336141912605477973125878270021145885425 : Int) * 7 * 589877049550402713201612844869081184160857144811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH4)) = N3.frac (85619721336141912605477973125878270021145885425) (589877049550402713201612844869081184160857144811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (589877049550402713201612844869081184160857144811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (589877049550402713201612844869081184160857144811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85619721336141912605477973125878270021145885425 : Int) * 589877049550402713201612844869081184160857144811 = (85619721336141912605477973125878270021145885425 : Int) * 589877049550402713201612844869081184160857144811 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH4)) = q11EdgeS001G026082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F02LogY ^ 2) 3 2 q11EdgeS001G026082F02LogH4 q11EdgeS001G026082F02LogH3 q11EdgeS001G026082F02LogH4_exact hBridge32
theorem q11EdgeS001G026082F02LogH2_exact : hsum (q11EdgeS001G026082F02LogY ^ 2) 2 4 = q11EdgeS001G026082F02LogH2 := by
  have hBridge1 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt2 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge6 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge8 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F02LogH2 = N3.frac (138609434445666366202697660668959627243088281708228505924631328884053664) (682992462357558532362586437050021143239193926428395847895573097360682695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F02LogH3 = N3.frac (85619721336141912605477973125878270021145885425) (589877049550402713201612844869081184160857144811) := rfl
  have hInt19 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (589877049550402713201612844869081184160857144811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136598492471511706472517287410004228647838785285679169579114619472136539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4697380329608239879761 : Int) * (85619721336141912605477973125878270021145885425 : Int) * (136598492471511706472517287410004228647838785285679169579114619472136539 : Int) = (402188394830931946036074651791079719049899284509867269103341882383425 : Int) * 231571125839910971872849 * 589877049550402713201612844869081184160857144811 := rfl
  have hBridge23 : ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH3) = N3.frac (402188394830931946036074651791079719049899284509867269103341882383425) (136598492471511706472517287410004228647838785285679169579114619472136539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136598492471511706472517287410004228647838785285679169579114619472136539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (682992462357558532362586437050021143239193926428395847895573097360682695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136598492471511706472517287410004228647838785285679169579114619472136539 + (402188394830931946036074651791079719049899284509867269103341882383425 : Int) * 5) * (682992462357558532362586437050021143239193926428395847895573097360682695 : Int) = (138609434445666366202697660668959627243088281708228505924631328884053664 : Int) * 5 * 136598492471511706472517287410004228647838785285679169579114619472136539 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH3)) = N3.frac (138609434445666366202697660668959627243088281708228505924631328884053664) (682992462357558532362586437050021143239193926428395847895573097360682695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (682992462357558532362586437050021143239193926428395847895573097360682695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (682992462357558532362586437050021143239193926428395847895573097360682695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138609434445666366202697660668959627243088281708228505924631328884053664 : Int) * 682992462357558532362586437050021143239193926428395847895573097360682695 = (138609434445666366202697660668959627243088281708228505924631328884053664 : Int) * 682992462357558532362586437050021143239193926428395847895573097360682695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH3)) = q11EdgeS001G026082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F02LogY ^ 2) 2 3 q11EdgeS001G026082F02LogH3 q11EdgeS001G026082F02LogH2 q11EdgeS001G026082F02LogH3_exact hBridge32
theorem q11EdgeS001G026082F02LogH1_exact : hsum (q11EdgeS001G026082F02LogY ^ 2) 1 5 = q11EdgeS001G026082F02LogH1 := by
  have hBridge1 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt2 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge6 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge8 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F02LogH1 = N3.frac (160114637140902432414035577240424598901509062752044046794126275232000797610661494747226269130967) (474484000344938533299360819059227749725853373852278657904411328228957450084020491115564123944165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F02LogH2 = N3.frac (138609434445666366202697660668959627243088281708228505924631328884053664) (682992462357558532362586437050021143239193926428395847895573097360682695) := rfl
  have hInt19 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (682992462357558532362586437050021143239193926428395847895573097360682695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158161333448312844433120273019742583241951124617426219301470442742985816694673497038521374648055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4697380329608239879761 : Int) * (138609434445666366202697660668959627243088281708228505924631328884053664 : Int) * (158161333448312844433120273019742583241951124617426219301470442742985816694673497038521374648055 : Int) = (651101230863195993638434740227338553185979378205942497551944163004993638662665902901631494304 : Int) * 231571125839910971872849 * 682992462357558532362586437050021143239193926428395847895573097360682695 := rfl
  have hBridge23 : ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH2) = N3.frac (651101230863195993638434740227338553185979378205942497551944163004993638662665902901631494304) (158161333448312844433120273019742583241951124617426219301470442742985816694673497038521374648055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158161333448312844433120273019742583241951124617426219301470442742985816694673497038521374648055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (474484000344938533299360819059227749725853373852278657904411328228957450084020491115564123944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158161333448312844433120273019742583241951124617426219301470442742985816694673497038521374648055 + (651101230863195993638434740227338553185979378205942497551944163004993638662665902901631494304 : Int) * 3) * (474484000344938533299360819059227749725853373852278657904411328228957450084020491115564123944165 : Int) = (160114637140902432414035577240424598901509062752044046794126275232000797610661494747226269130967 : Int) * 3 * 158161333448312844433120273019742583241951124617426219301470442742985816694673497038521374648055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH2)) = N3.frac (160114637140902432414035577240424598901509062752044046794126275232000797610661494747226269130967) (474484000344938533299360819059227749725853373852278657904411328228957450084020491115564123944165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (474484000344938533299360819059227749725853373852278657904411328228957450084020491115564123944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (474484000344938533299360819059227749725853373852278657904411328228957450084020491115564123944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160114637140902432414035577240424598901509062752044046794126275232000797610661494747226269130967 : Int) * 474484000344938533299360819059227749725853373852278657904411328228957450084020491115564123944165 = (160114637140902432414035577240424598901509062752044046794126275232000797610661494747226269130967 : Int) * 474484000344938533299360819059227749725853373852278657904411328228957450084020491115564123944165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH2)) = q11EdgeS001G026082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F02LogY ^ 2) 1 4 q11EdgeS001G026082F02LogH2 q11EdgeS001G026082F02LogH1 q11EdgeS001G026082F02LogH2_exact hBridge32
theorem q11EdgeS001G026082F02LogH0_exact : hsum (q11EdgeS001G026082F02LogY ^ 2) 0 6 = q11EdgeS001G026082F02LogH0 := by
  have hBridge1 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt2 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge6 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge8 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F02LogH0 = N3.frac (36876304499963386024929997216889973581798846823814414871910494243392776041218549921792058388043951396544875982932378324) (36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F02LogH1 = N3.frac (160114637140902432414035577240424598901509062752044046794126275232000797610661494747226269130967) (474484000344938533299360819059227749725853373852278657904411328228957450084020491115564123944165) := rfl
  have hInt19 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (474484000344938533299360819059227749725853373852278657904411328228957450084020491115564123944165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4697380329608239879761 : Int) * (160114637140902432414035577240424598901509062752044046794126275232000797610661494747226269130967 : Int) * (36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695 : Int) = (250706448996011998324167114780625347652385255337039611654013117598625227058931487873840782528196583190874331347219629 : Int) * 231571125839910971872849 * 474484000344938533299360819059227749725853373852278657904411328228957450084020491115564123944165 := rfl
  have hBridge23 : ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH1) = N3.frac (250706448996011998324167114780625347652385255337039611654013117598625227058931487873840782528196583190874331347219629) (36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695 + (250706448996011998324167114780625347652385255337039611654013117598625227058931487873840782528196583190874331347219629 : Int) * 1) * (36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695 : Int) = (36876304499963386024929997216889973581798846823814414871910494243392776041218549921792058388043951396544875982932378324 : Int) * 1 * 36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH1)) = N3.frac (36876304499963386024929997216889973581798846823814414871910494243392776041218549921792058388043951396544875982932378324) (36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36876304499963386024929997216889973581798846823814414871910494243392776041218549921792058388043951396544875982932378324 : Int) * 36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695 = (36876304499963386024929997216889973581798846823814414871910494243392776041218549921792058388043951396544875982932378324 : Int) * 36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082F02LogY ^ 2) * q11EdgeS001G026082F02LogH1)) = q11EdgeS001G026082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F02LogY ^ 2) 0 5 q11EdgeS001G026082F02LogH1 q11EdgeS001G026082F02LogH0 q11EdgeS001G026082F02LogH1_exact hBridge32
theorem q11EdgeS001G026082F02LogP0_exact : (q11EdgeS001G026082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082F02LogP0 := by
  have hBridge1 : q11EdgeS001G026082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082F02LogP1_exact : (q11EdgeS001G026082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082F02LogP1 := by
  have hBridge1 : q11EdgeS001G026082F02LogP1 = N3.frac (4697380329608239879761) (231571125839910971872849) := rfl
  have hBridge2 : q11EdgeS001G026082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt4 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge8 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge10 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4697380329608239879761 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 1 * 231571125839910971872849 := rfl
  have hBridge15 : (q11EdgeS001G026082F02LogP0 * (q11EdgeS001G026082F02LogY ^ 2)) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4697380329608239879761 : Int) * 231571125839910971872849 = (4697380329608239879761 : Int) * 231571125839910971872849 := rfl
  have hBridge19 : (q11EdgeS001G026082F02LogP0 * (q11EdgeS001G026082F02LogY ^ 2)) = q11EdgeS001G026082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F02LogY ^ 2) 0 q11EdgeS001G026082F02LogP0 q11EdgeS001G026082F02LogP1 q11EdgeS001G026082F02LogP0_exact hBridge19
theorem q11EdgeS001G026082F02LogP2_exact : (q11EdgeS001G026082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082F02LogP2 := by
  have hBridge1 : q11EdgeS001G026082F02LogP2 = N3.frac (22065381960990416334375248994069675737417121) (53625186322763883018328440442643744014623376801) := rfl
  have hBridge2 : q11EdgeS001G026082F02LogP1 = N3.frac (4697380329608239879761) (231571125839910971872849) := rfl
  have hBridge3 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt4 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge8 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge10 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge9.trans hBridge8
  have hInt11 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53625186322763883018328440442643744014623376801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4697380329608239879761 : Int) * (4697380329608239879761 : Int) * (53625186322763883018328440442643744014623376801 : Int) = (22065381960990416334375248994069675737417121 : Int) * 231571125839910971872849 * 231571125839910971872849 := rfl
  have hBridge15 : (q11EdgeS001G026082F02LogP1 * (q11EdgeS001G026082F02LogY ^ 2)) = N3.frac (22065381960990416334375248994069675737417121) (53625186322763883018328440442643744014623376801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53625186322763883018328440442643744014623376801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53625186322763883018328440442643744014623376801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22065381960990416334375248994069675737417121 : Int) * 53625186322763883018328440442643744014623376801 = (22065381960990416334375248994069675737417121 : Int) * 53625186322763883018328440442643744014623376801 := rfl
  have hBridge19 : (q11EdgeS001G026082F02LogP1 * (q11EdgeS001G026082F02LogY ^ 2)) = q11EdgeS001G026082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F02LogY ^ 2) 1 q11EdgeS001G026082F02LogP1 q11EdgeS001G026082F02LogP2 q11EdgeS001G026082F02LogP1_exact hBridge19
theorem q11EdgeS001G026082F02LogP3_exact : (q11EdgeS001G026082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082F02LogP3 := by
  have hBridge1 : q11EdgeS001G026082F02LogP3 = N3.frac (103649491188848872317447930352913664283559129225795657685742788081) (12418044770137427861137935219091293513439889571425379052646783588376049) := rfl
  have hBridge2 : q11EdgeS001G026082F02LogP2 = N3.frac (22065381960990416334375248994069675737417121) (53625186322763883018328440442643744014623376801) := rfl
  have hBridge3 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt4 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge8 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge10 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge9.trans hBridge8
  have hInt11 : (53625186322763883018328440442643744014623376801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12418044770137427861137935219091293513439889571425379052646783588376049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22065381960990416334375248994069675737417121 : Int) * (4697380329608239879761 : Int) * (12418044770137427861137935219091293513439889571425379052646783588376049 : Int) = (103649491188848872317447930352913664283559129225795657685742788081 : Int) * 53625186322763883018328440442643744014623376801 * 231571125839910971872849 := rfl
  have hBridge15 : (q11EdgeS001G026082F02LogP2 * (q11EdgeS001G026082F02LogY ^ 2)) = N3.frac (103649491188848872317447930352913664283559129225795657685742788081) (12418044770137427861137935219091293513439889571425379052646783588376049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12418044770137427861137935219091293513439889571425379052646783588376049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12418044770137427861137935219091293513439889571425379052646783588376049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103649491188848872317447930352913664283559129225795657685742788081 : Int) * 12418044770137427861137935219091293513439889571425379052646783588376049 = (103649491188848872317447930352913664283559129225795657685742788081 : Int) * 12418044770137427861137935219091293513439889571425379052646783588376049 := rfl
  have hBridge19 : (q11EdgeS001G026082F02LogP2 * (q11EdgeS001G026082F02LogY ^ 2)) = q11EdgeS001G026082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F02LogY ^ 2) 2 q11EdgeS001G026082F02LogP2 q11EdgeS001G026082F02LogP3 q11EdgeS001G026082F02LogP2_exact hBridge19
theorem q11EdgeS001G026082F02LogP4_exact : (q11EdgeS001G026082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082F02LogP4 := by
  have hBridge1 : q11EdgeS001G026082F02LogP4 = N3.frac (486881081084401271035806818563903645021135041193467446756057648335637167595360343928641) (2875660608151142626056732236722592422580929538498658532754008049872469394448609037064024993601) := rfl
  have hBridge2 : q11EdgeS001G026082F02LogP3 = N3.frac (103649491188848872317447930352913664283559129225795657685742788081) (12418044770137427861137935219091293513439889571425379052646783588376049) := rfl
  have hBridge3 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt4 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge8 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge10 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge9.trans hBridge8
  have hInt11 : (12418044770137427861137935219091293513439889571425379052646783588376049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2875660608151142626056732236722592422580929538498658532754008049872469394448609037064024993601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103649491188848872317447930352913664283559129225795657685742788081 : Int) * (4697380329608239879761 : Int) * (2875660608151142626056732236722592422580929538498658532754008049872469394448609037064024993601 : Int) = (486881081084401271035806818563903645021135041193467446756057648335637167595360343928641 : Int) * 12418044770137427861137935219091293513439889571425379052646783588376049 * 231571125839910971872849 := rfl
  have hBridge15 : (q11EdgeS001G026082F02LogP3 * (q11EdgeS001G026082F02LogY ^ 2)) = N3.frac (486881081084401271035806818563903645021135041193467446756057648335637167595360343928641) (2875660608151142626056732236722592422580929538498658532754008049872469394448609037064024993601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2875660608151142626056732236722592422580929538498658532754008049872469394448609037064024993601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2875660608151142626056732236722592422580929538498658532754008049872469394448609037064024993601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (486881081084401271035806818563903645021135041193467446756057648335637167595360343928641 : Int) * 2875660608151142626056732236722592422580929538498658532754008049872469394448609037064024993601 = (486881081084401271035806818563903645021135041193467446756057648335637167595360343928641 : Int) * 2875660608151142626056732236722592422580929538498658532754008049872469394448609037064024993601 := rfl
  have hBridge19 : (q11EdgeS001G026082F02LogP3 * (q11EdgeS001G026082F02LogY ^ 2)) = q11EdgeS001G026082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F02LogY ^ 2) 3 q11EdgeS001G026082F02LogP3 q11EdgeS001G026082F02LogP4 q11EdgeS001G026082F02LogP3_exact hBridge19
theorem q11EdgeS001G026082F02LogP5_exact : (q11EdgeS001G026082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082F02LogP5 := by
  have hBridge1 : q11EdgeS001G026082F02LogP5 = N3.frac (2287065613144261009522878324753647722822611227497243471453018480635393794265774283826597394195513208204134801) (665919964563043164120106001856533604257208392154134095641026929559893651166538516980331229191195542060981848210639249) := rfl
  have hBridge2 : q11EdgeS001G026082F02LogP4 = N3.frac (486881081084401271035806818563903645021135041193467446756057648335637167595360343928641) (2875660608151142626056732236722592422580929538498658532754008049872469394448609037064024993601) := rfl
  have hBridge3 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt4 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge8 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge10 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge9.trans hBridge8
  have hInt11 : (2875660608151142626056732236722592422580929538498658532754008049872469394448609037064024993601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (665919964563043164120106001856533604257208392154134095641026929559893651166538516980331229191195542060981848210639249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (486881081084401271035806818563903645021135041193467446756057648335637167595360343928641 : Int) * (4697380329608239879761 : Int) * (665919964563043164120106001856533604257208392154134095641026929559893651166538516980331229191195542060981848210639249 : Int) = (2287065613144261009522878324753647722822611227497243471453018480635393794265774283826597394195513208204134801 : Int) * 2875660608151142626056732236722592422580929538498658532754008049872469394448609037064024993601 * 231571125839910971872849 := rfl
  have hBridge15 : (q11EdgeS001G026082F02LogP4 * (q11EdgeS001G026082F02LogY ^ 2)) = N3.frac (2287065613144261009522878324753647722822611227497243471453018480635393794265774283826597394195513208204134801) (665919964563043164120106001856533604257208392154134095641026929559893651166538516980331229191195542060981848210639249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (665919964563043164120106001856533604257208392154134095641026929559893651166538516980331229191195542060981848210639249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (665919964563043164120106001856533604257208392154134095641026929559893651166538516980331229191195542060981848210639249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2287065613144261009522878324753647722822611227497243471453018480635393794265774283826597394195513208204134801 : Int) * 665919964563043164120106001856533604257208392154134095641026929559893651166538516980331229191195542060981848210639249 = (2287065613144261009522878324753647722822611227497243471453018480635393794265774283826597394195513208204134801 : Int) * 665919964563043164120106001856533604257208392154134095641026929559893651166538516980331229191195542060981848210639249 := rfl
  have hBridge19 : (q11EdgeS001G026082F02LogP4 * (q11EdgeS001G026082F02LogY ^ 2)) = q11EdgeS001G026082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F02LogY ^ 2) 4 q11EdgeS001G026082F02LogP4 q11EdgeS001G026082F02LogP5 q11EdgeS001G026082F02LogP4_exact hBridge19
theorem q11EdgeS001G026082F02LogP6_exact : (q11EdgeS001G026082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082F02LogP6 := by
  have hBridge1 : q11EdgeS001G026082F02LogP6 = N3.frac (10743217023707260018918833375737654572409370137335871893072054044645692426974903947106221568168918010297019103765499839103275662561) (154207835913137523564531331809087830739465882590849140274277840050885914770966480380413167649349960389412110646333410896443694387109036850401) := rfl
  have hBridge2 : q11EdgeS001G026082F02LogP5 = N3.frac (2287065613144261009522878324753647722822611227497243471453018480635393794265774283826597394195513208204134801) (665919964563043164120106001856533604257208392154134095641026929559893651166538516980331229191195542060981848210639249) := rfl
  have hBridge3 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hInt4 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge8 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge10 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge9.trans hBridge8
  have hInt11 : (665919964563043164120106001856533604257208392154134095641026929559893651166538516980331229191195542060981848210639249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (154207835913137523564531331809087830739465882590849140274277840050885914770966480380413167649349960389412110646333410896443694387109036850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2287065613144261009522878324753647722822611227497243471453018480635393794265774283826597394195513208204134801 : Int) * (4697380329608239879761 : Int) * (154207835913137523564531331809087830739465882590849140274277840050885914770966480380413167649349960389412110646333410896443694387109036850401 : Int) = (10743217023707260018918833375737654572409370137335871893072054044645692426974903947106221568168918010297019103765499839103275662561 : Int) * 665919964563043164120106001856533604257208392154134095641026929559893651166538516980331229191195542060981848210639249 * 231571125839910971872849 := rfl
  have hBridge15 : (q11EdgeS001G026082F02LogP5 * (q11EdgeS001G026082F02LogY ^ 2)) = N3.frac (10743217023707260018918833375737654572409370137335871893072054044645692426974903947106221568168918010297019103765499839103275662561) (154207835913137523564531331809087830739465882590849140274277840050885914770966480380413167649349960389412110646333410896443694387109036850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (154207835913137523564531331809087830739465882590849140274277840050885914770966480380413167649349960389412110646333410896443694387109036850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (154207835913137523564531331809087830739465882590849140274277840050885914770966480380413167649349960389412110646333410896443694387109036850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10743217023707260018918833375737654572409370137335871893072054044645692426974903947106221568168918010297019103765499839103275662561 : Int) * 154207835913137523564531331809087830739465882590849140274277840050885914770966480380413167649349960389412110646333410896443694387109036850401 = (10743217023707260018918833375737654572409370137335871893072054044645692426974903947106221568168918010297019103765499839103275662561 : Int) * 154207835913137523564531331809087830739465882590849140274277840050885914770966480380413167649349960389412110646333410896443694387109036850401 := rfl
  have hBridge19 : (q11EdgeS001G026082F02LogP5 * (q11EdgeS001G026082F02LogY ^ 2)) = q11EdgeS001G026082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F02LogY ^ 2) 5 q11EdgeS001G026082F02LogP5 q11EdgeS001G026082F02LogP6 q11EdgeS001G026082F02LogP5_exact hBridge19
def q11EdgeS001G026082F02LogPositive : QI := ⟨((3495277588045 : Rat) / 1099511627776), ((873819397023 : Rat) / 274877906944)⟩
theorem q11EdgeS001G026082F02LogPositive_exact : logPos q11EdgeS001G026082F02LogArgument q11EdgeS001G026082F02LogK = q11EdgeS001G026082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082F02LogArgument q11EdgeS001G026082F02LogK q11EdgeS001G026082F02LogDown q11EdgeS001G026082F02LogUp q11EdgeS001G026082F02LogY q11EdgeS001G026082F02LogH0 q11EdgeS001G026082F02LogP6 q11EdgeS001G026082F02LogPositive
    q11EdgeS001G026082F02LogDown_exact q11EdgeS001G026082F02LogUp_exact q11EdgeS001G026082F02LogY_exact q11EdgeS001G026082F02LogH0_exact q11EdgeS001G026082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F02LogDown = N3.frac (206340469513) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G026082F02LogUp = N3.frac (825361878053) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082F02LogY = N3.frac (-68537437431) (481218376457) := rfl
  have hBridge7 : q11EdgeS001G026082F02LogH0 = N3.frac (36876304499963386024929997216889973581798846823814414871910494243392776041218549921792058388043951396544875982932378324) (36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695) := rfl
  have hBridge8 : q11EdgeS001G026082F02LogP6 = N3.frac (10743217023707260018918833375737654572409370137335871893072054044645692426974903947106221568168918010297019103765499839103275662561) (154207835913137523564531331809087830739465882590849140274277840050885914770966480380413167649349960389412110646333410896443694387109036850401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206340469513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206340469512 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481218376457 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481218376456 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68537437431 : Int) * 1 < (0 : Int) * 481218376457 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68537437430 rfl
  have hBridge16 : q11EdgeS001G026082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G026082F02LogY) = N3.frac (68537437431) (481218376457) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68537437431) (481218376457))
  have hInt18 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68537437431 : Int) * (36876304499963386024929997216889973581798846823814414871910494243392776041218549921792058388043951396544875982932378324 : Int) * (17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615 : Int) = (-2527407412352744311474539490407600700773781424615133540039441378638818073082412242261373145163261037318699507263882503285170645644 : Int) * 481218376457 * 36625598050967374026605830102109348234146461568477375260256481125794150814159618433918217605515754813354001651585158695 := rfl
  have hBridge22 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogH0) = N3.frac (-2527407412352744311474539490407600700773781424615133540039441378638818073082412242261373145163261037318699507263882503285170645644) (17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2527407412352744311474539490407600700773781424615133540039441378638818073082412242261373145163261037318699507263882503285170645644 : Int) * (17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615 : Int) = (-5054814824705488622949078980815201401547562849230267080078882757277636146164824484522746290326522074637399014527765006570341291288 : Int) * 1 * 17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogH0)) = N3.frac (-5054814824705488622949078980815201401547562849230267080078882757277636146164824484522746290326522074637399014527765006570341291288) (17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (154207835913137523564531331809087830739465882590849140274277840050885914770966480380413167649349960389412110646333410896443694387109036850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74207644435067497166689346963277206586561789775711004087802233867420050170613764689429968279084743010010155377922208911501707568079694382982954009409257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68537437431 : Int) * (10743217023707260018918833375737654572409370137335871893072054044645692426974903947106221568168918010297019103765499839103275662561 : Int) * (74207644435067497166689346963277206586561789775711004087802233867420050170613764689429968279084743010010155377922208911501707568079694382982954009409257 : Int) = (736312564569990377207097418757134013727198264705777196903257426459554625277463015882027594239199919369700960550139641718981322869919606720791 : Int) * 481218376457 * 154207835913137523564531331809087830739465882590849140274277840050885914770966480380413167649349960389412110646333410896443694387109036850401 := rfl
  have hBridge32 : ((-q11EdgeS001G026082F02LogY) * q11EdgeS001G026082F02LogP6) = N3.frac (736312564569990377207097418757134013727198264705777196903257426459554625277463015882027594239199919369700960550139641718981322869919606720791) (74207644435067497166689346963277206586561789775711004087802233867420050170613764689429968279084743010010155377922208911501707568079694382982954009409257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481218376457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68537437431 : Int) * (-68537437431 : Int) * (231571125839910971872849 : Int) = (4697380329608239879761 : Int) * 481218376457 * 481218376457 := rfl
  have hBridge37 : (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) = N3.frac (4697380329608239879761) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G026082F02LogY ^ 2) = (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogY) := pow_two q11EdgeS001G026082F02LogY
  have hBridge39 : (q11EdgeS001G026082F02LogY ^ 2) = N3.frac (4697380329608239879761) (231571125839910971872849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231571125839910971872849 - (4697380329608239879761 : Int) * 1) * (231571125839910971872849 : Int) = (226873745510302731993088 : Int) * 1 * 231571125839910971872849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G026082F02LogY ^ 2)) = N3.frac (226873745510302731993088) (231571125839910971872849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (74207644435067497166689346963277206586561789775711004087802233867420050170613764689429968279084743010010155377922208911501707568079694382982954009409257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231571125839910971872849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (72702355172377516021022347659934912111703047551339892045028173195997953221801344819221473756000076876747191703317335185850373265570423946209369505398784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (226873745510302731993088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (736312564569990377207097418757134013727198264705777196903257426459554625277463015882027594239199919369700960550139641718981322869919606720791 : Int) * 231571125839910971872849 * (72702355172377516021022347659934912111703047551339892045028173195997953221801344819221473756000076876747191703317335185850373265570423946209369505398784 : Int) = (736312564569990377207097418757134013727198264705777196903257426459554625277463015882027594239199919369700960550139641718981322869919606720791 : Int) * 74207644435067497166689346963277206586561789775711004087802233867420050170613764689429968279084743010010155377922208911501707568079694382982954009409257 * (226873745510302731993088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G026082F02LogY) * q11EdgeS001G026082F02LogP6) / ((1 : Rat) - (q11EdgeS001G026082F02LogY ^ 2))) = N3.frac (736312564569990377207097418757134013727198264705777196903257426459554625277463015882027594239199919369700960550139641718981322869919606720791) (72702355172377516021022347659934912111703047551339892045028173195997953221801344819221473756000076876747191703317335185850373265570423946209369505398784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (72702355172377516021022347659934912111703047551339892045028173195997953221801344819221473756000076876747191703317335185850373265570423946209369505398784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36351177586188758010511173829967456055851523775669946022514086597998976610900672409610736878000038438373595851658667592925186632785211973104684752699392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (736312564569990377207097418757134013727198264705777196903257426459554625277463015882027594239199919369700960550139641718981322869919606720791 : Int) * (36351177586188758010511173829967456055851523775669946022514086597998976610900672409610736878000038438373595851658667592925186632785211973104684752699392 : Int) = (736312564569990377207097418757134013727198264705777196903257426459554625277463015882027594239199919369700960550139641718981322869919606720791 : Int) * 1 * 72702355172377516021022347659934912111703047551339892045028173195997953221801344819221473756000076876747191703317335185850373265570423946209369505398784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G026082F02LogY) * q11EdgeS001G026082F02LogP6) / ((1 : Rat) - (q11EdgeS001G026082F02LogY ^ 2)))) = N3.frac (736312564569990377207097418757134013727198264705777196903257426459554625277463015882027594239199919369700960550139641718981322869919606720791) (36351177586188758010511173829967456055851523775669946022514086597998976610900672409610736878000038438373595851658667592925186632785211973104684752699392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G026082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G026082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G026082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G026082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((825361878053 : Int) * 274877906944 - (206340469513 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G026082F02LogUp - q11EdgeS001G026082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825361878052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206340469513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (825361878052 : Int) = (1 : Int) * 1099511627776 * (206340469513 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G026082F02LogUp - q11EdgeS001G026082F02LogDown) / q11EdgeS001G026082F02LogDown) = N3.frac (1) (825361878052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36351177586188758010511173829967456055851523775669946022514086597998976610900672409610736878000038438373595851658667592925186632785211973104684752699392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5054814824705488622949078980815201401547562849230267080078882757277636146164824484522746290326522074637399014527765006570341291288 : Int) * 36351177586188758010511173829967456055851523775669946022514086597998976610900672409610736878000038438373595851658667592925186632785211973104684752699392 - (736312564569990377207097418757134013727198264705777196903257426459554625277463015882027594239199919369700960550139641718981322869919606720791 : Int) * 17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615) * (1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560 : Int) = (-573402386111466461406211246894288587196788974581144273370879575929449337313648748561724578014208126261968193501463132544405382995079789233475578274952177 : Int) * 17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615 * 36351177586188758010511173829967456055851523775669946022514086597998976610900672409610736878000038438373595851658667592925186632785211973104684752699392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082F02LogY) * q11EdgeS001G026082F02LogP6) / ((1 : Rat) - (q11EdgeS001G026082F02LogY ^ 2))))) = N3.frac (-573402386111466461406211246894288587196788974581144273370879575929449337313648748561724578014208126261968193501463132544405382995079789233475578274952177) (1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G026082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (38133902878577836810648242199863626157223392632710400223508353479193567535391559267589388433265726358614879071068319656579690261901601000228074291200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-573402386111466461406211246894288587196788974581144273370879575929449337313648748561724578014208126261968193501463132544405382995079789233475578274952177 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560) * (38133902878577836810648242199863626157223392632710400223508353479193567535391559267589388433265726358614879071068319656579690261901601000228074291200000000000000000000 : Int) = (121225253748153742278194741153653334136970954260456091297990831946266355012625579916216244217490168452225826578135671080661391848787361347970710937477444192632529723027 : Int) * 1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082F02LogY) * q11EdgeS001G026082F02LogP6) / ((1 : Rat) - (q11EdgeS001G026082F02LogY ^ 2))))) + ((q11EdgeS001G026082F02LogK : Rat) * L2.lo)) = N3.frac (121225253748153742278194741153653334136970954260456091297990831946266355012625579916216244217490168452225826578135671080661391848787361347970710937477444192632529723027) (38133902878577836810648242199863626157223392632710400223508353479193567535391559267589388433265726358614879071068319656579690261901601000228074291200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36351177586188758010511173829967456055851523775669946022514086597998976610900672409610736878000038438373595851658667592925186632785211973104684752699392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5054814824705488622949078980815201401547562849230267080078882757277636146164824484522746290326522074637399014527765006570341291288 : Int) * 36351177586188758010511173829967456055851523775669946022514086597998976610900672409610736878000038438373595851658667592925186632785211973104684752699392 + (736312564569990377207097418757134013727198264705777196903257426459554625277463015882027594239199919369700960550139641718981322869919606720791 : Int) * 17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615) * (1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560 : Int) = (-573402386030472079303512305401507871133504233071152464253244084270091020403097739781203646267185090895656202370796026883890022405991843717784421535665167 : Int) * 17624910830853183267359928284027839088318400125134028252277361684766524839576896309620733617241525619417095737579906647684596843615 * 36351177586188758010511173829967456055851523775669946022514086597998976610900672409610736878000038438373595851658667592925186632785211973104684752699392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F02LogY) * q11EdgeS001G026082F02LogP6) / ((1 : Rat) - (q11EdgeS001G026082F02LogY ^ 2))))) = N3.frac (-573402386030472079303512305401507871133504233071152464253244084270091020403097739781203646267185090895656202370796026883890022405991843717784421535665167) (1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825361878052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-573402386030472079303512305401507871133504233071152464253244084270091020403097739781203646267185090895656202370796026883890022405991843717784421535665167 : Int) * 825361878052 + (1 : Int) * 1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560) * (1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560 : Int) = (-573402386028049730003882525884362101013798474093940368759724309583362338612466197842593904951120958382069638074202664683051408094358616915663741490383887 : Int) * 1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560 * 825361878052 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F02LogY) * q11EdgeS001G026082F02LogP6) / ((1 : Rat) - (q11EdgeS001G026082F02LogY ^ 2))))) + ((q11EdgeS001G026082F02LogUp - q11EdgeS001G026082F02LogDown) / q11EdgeS001G026082F02LogDown)) = N3.frac (-573402386028049730003882525884362101013798474093940368759724309583362338612466197842593904951120958382069638074202664683051408094358616915663741490383887) (1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G026082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (38133902878577836810648242199863626157223392632710400223508353479193567535391559267589388433265726358614879071068319656579690261901601000228074291200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-573402386028049730003882525884362101013798474093940368759724309583362338612466197842593904951120958382069638074202664683051408094358616915663741490383887 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560) * (38133902878577836810648242199863626157223392632710400223508353479193567535391559267589388433265726358614879071068319656579690261901601000228074291200000000000000000000 : Int) = (121225253749744790164324602887016073597646786499424844254886935526443590308061941697023365334721248560726145259255789764131292242462732630660115675113709437929080250733 : Int) * 1999314767240381690578114560648210083071833807661847031238274762889943713599536982528590528290002114110547771841226717610885264803186658520757661398466560 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F02LogY) * q11EdgeS001G026082F02LogP6) / ((1 : Rat) - (q11EdgeS001G026082F02LogY ^ 2))))) + ((q11EdgeS001G026082F02LogUp - q11EdgeS001G026082F02LogDown) / q11EdgeS001G026082F02LogDown)) + ((q11EdgeS001G026082F02LogK : Rat) * L2.hi)) = N3.frac (121225253749744790164324602887016073597646786499424844254886935526443590308061941697023365334721248560726145259255789764131292242462732630660115675113709437929080250733) (38133902878577836810648242199863626157223392632710400223508353479193567535391559267589388433265726358614879071068319656579690261901601000228074291200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (38133902878577836810648242199863626157223392632710400223508353479193567535391559267589388433265726358614879071068319656579690261901601000228074291200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495277588045 : Int) * 38133902878577836810648242199863626157223392632710400223508353479193567535391559267589388433265726358614879071068319656579690261901601000228074291200000000000000000000 ≤ (121225253748153742278194741153653334136970954260456091297990831946266355012625579916216244217490168452225826578135671080661391848787361347970710937477444192632529723027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13342379687687107318033483403210305434088947017461654898805338812023953823392033924113014878865844700009290607213453385367428202038933797182658821590862374119199997952 rfl
  have hInt115 : (121225253748153742278194741153653334136970954260456091297990831946266355012625579916216244217490168452225826578135671080661391848787361347970710937477444192632529723027 : Int) * 1099511627776 < ((3495277588045 : Int)+1) * 38133902878577836810648242199863626157223392632710400223508353479193567535391559267589388433265726358614879071068319656579690261901601000228074291200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24791523190890729492614758796653320723134445615248745324703014667169613711999525343476373554399881658605588463854866271212262059862667203045415469609137625880800002047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082F02LogY) * q11EdgeS001G026082F02LogP6) / ((1 : Rat) - (q11EdgeS001G026082F02LogY ^ 2))))) + ((q11EdgeS001G026082F02LogK : Rat) * L2.lo))) = N3.frac (3495277588045) 1099511627776 := root129_rdn_cert (3495277588045 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (38133902878577836810648242199863626157223392632710400223508353479193567535391559267589388433265726358614879071068319656579690261901601000228074291200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495277588092 : Int)-1) * 38133902878577836810648242199863626157223392632710400223508353479193567535391559267589388433265726358614879071068319656579690261901601000228074291200000000000000000000 < (121225253749744790164324602887016073597646786499424844254886935526443590308061941697023365334721248560726145259255789764131292242462732630660115675113709437929080250733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8558498421314781399692892883756148333845069150431256569994385033714253029852162314129758984482519496848025982371034933292370505557741893627451891697060929975047159807 rfl
  have hInt119 : (121225253749744790164324602887016073597646786499424844254886935526443590308061941697023365334721248560726145259255789764131292242462732630660115675113709437929080250733 : Int) * 1099511627776 ≤ (3495277588092 : Int) * 38133902878577836810648242199863626157223392632710400223508353479193567535391559267589388433265726358614879071068319656579690261901601000228074291200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29575404457263055410955349316107477823378323482279143653513968445479314505539396953459629448783206861766853088697284723287319756343859106600622399502939070024952840192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F02LogY) * q11EdgeS001G026082F02LogP6) / ((1 : Rat) - (q11EdgeS001G026082F02LogY ^ 2))))) + ((q11EdgeS001G026082F02LogUp - q11EdgeS001G026082F02LogDown) / q11EdgeS001G026082F02LogDown)) + ((q11EdgeS001G026082F02LogK : Rat) * L2.hi))) = N3.frac (3495277588092) 1099511627776 := root129_rup_cert (3495277588092 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G026082F02LogPositive.lo = N3.frac (3495277588045) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G026082F02LogPositive.hi = N3.frac (873819397023) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495277588045 : Int) * 1099511627776 = (3495277588045 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082F02LogY) * q11EdgeS001G026082F02LogP6) / ((1 : Rat) - (q11EdgeS001G026082F02LogY ^ 2))))) + ((q11EdgeS001G026082F02LogK : Rat) * L2.lo))) = q11EdgeS001G026082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495277588092 : Int) * 274877906944 = (873819397023 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G026082F02LogY * q11EdgeS001G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F02LogY) * q11EdgeS001G026082F02LogP6) / ((1 : Rat) - (q11EdgeS001G026082F02LogY ^ 2))))) + ((q11EdgeS001G026082F02LogUp - q11EdgeS001G026082F02LogDown) / q11EdgeS001G026082F02LogDown)) + ((q11EdgeS001G026082F02LogK : Rat) * L2.hi))) = q11EdgeS001G026082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G026082F02LogValue : QI := ⟨((3495277588045 : Rat) / 1099511627776), ((873819397023 : Rat) / 274877906944)⟩
theorem q11EdgeS001G026082F02LogValue_exact : logI q11EdgeS001G026082F02LogArgument = q11EdgeS001G026082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082F02LogArgument q11EdgeS001G026082F02LogK q11EdgeS001G026082F02LogPositive q11EdgeS001G026082F02LogValue q11EdgeS001G026082F02LogK_exact q11EdgeS001G026082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F02LogArgument = N3.frac (603663861112623235721717616765080789452542361) (25130470502197057979084271764086584025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt7 : (0 : Int) * 25130470502197057979084271764086584025000000 < (603663861112623235721717616765080789452542361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603663861112623235721717616765080789452542360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082F02LogPositive.lo = N3.frac (3495277588045) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G026082F02LogPositive.hi = N3.frac (873819397023) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G026082F02LogValue.lo = N3.frac (3495277588045) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G026082F02LogValue.hi = N3.frac (873819397023) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3495277588045 : Int) * 1099511627776 = (3495277588045 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G026082F02LogPositive.lo = q11EdgeS001G026082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (873819397023 : Int) * 274877906944 = (873819397023 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G026082F02LogPositive.hi = q11EdgeS001G026082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082F02AtanMagnitude : Rat := ((24562618063049837590981 : Rat) / 584512618650000000000)
def q11EdgeS001G026082F02AtanReduced : Rat := ((584512618650000000000 : Rat) / 24562618063049837590981)
def q11EdgeS001G026082F02AtanRatio : Rat := ((584512618650000000000 : Rat) / 24562618063049837590981)
def q11EdgeS001G026082F02AtanDown : Rat := ((26164898999 : Rat) / 1099511627776)
def q11EdgeS001G026082F02AtanUp : Rat := ((3270612375 : Rat) / 137438953472)
def q11EdgeS001G026082F02AtanIndex : Nat := 0
theorem q11EdgeS001G026082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082F02AtanArgument = q11EdgeS001G026082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082F02AtanArgument = N3.frac (24562618063049837590981) (584512618650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (0 : Int) * 584512618650000000000 ≤ (24562618063049837590981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24562618063049837590981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082F02AtanMagnitude = N3.frac (24562618063049837590981) (584512618650000000000) := rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24562618063049837590981 : Int) * 584512618650000000000 = (24562618063049837590981 : Int) * 584512618650000000000 := rfl
  have hBridge11 : q11EdgeS001G026082F02AtanArgument = q11EdgeS001G026082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082F02AtanMagnitude = q11EdgeS001G026082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G026082F02AtanMagnitude = N3.frac (24562618063049837590981) (584512618650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (1 : Int) * 584512618650000000000 < (24562618063049837590981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23978105444399837590980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24562618063049837590981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24562618063049837590981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 584512618650000000000 * (24562618063049837590981 : Int) = (584512618650000000000 : Int) * 1 * (24562618063049837590981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082F02AtanMagnitude) = N3.frac (584512618650000000000) (24562618063049837590981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082F02AtanReduced = N3.frac (584512618650000000000) (24562618063049837590981) := rfl
  have hInt14 : (24562618063049837590981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24562618063049837590981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (584512618650000000000 : Int) * 24562618063049837590981 = (584512618650000000000 : Int) * 24562618063049837590981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082F02AtanMagnitude) = q11EdgeS001G026082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082F02AtanIndex_exact : atIdx q11EdgeS001G026082F02AtanReduced = q11EdgeS001G026082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G026082F02AtanReduced = N3.frac (584512618650000000000) (24562618063049837590981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24562618063049837590981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24562618063049837590980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (584512618650000000000 : Int) * 8 < (1 : Int) * 24562618063049837590981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19886517113849837590980 rfl
  have hBridge13 : q11EdgeS001G026082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082F02AtanIndex]
theorem q11EdgeS001G026082F02AtanRatio_exact : (q11EdgeS001G026082F02AtanReduced - (q11EdgeS001G026082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082F02AtanReduced * ((q11EdgeS001G026082F02AtanIndex : Rat) / 4)) = q11EdgeS001G026082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G026082F02AtanReduced = N3.frac (584512618650000000000) (24562618063049837590981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24562618063049837590981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24562618063049837590981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((584512618650000000000 : Int) * 1 - (0 : Int) * 24562618063049837590981) * (24562618063049837590981 : Int) = (584512618650000000000 : Int) * 24562618063049837590981 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082F02AtanReduced - ((q11EdgeS001G026082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (584512618650000000000) (24562618063049837590981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24562618063049837590981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (584512618650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24562618063049837590981 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082F02AtanReduced * ((q11EdgeS001G026082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082F02AtanReduced * ((q11EdgeS001G026082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24562618063049837590981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24562618063049837590981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (584512618650000000000 : Int) * 1 * (24562618063049837590981 : Int) = (584512618650000000000 : Int) * 24562618063049837590981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082F02AtanReduced - ((q11EdgeS001G026082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082F02AtanReduced * ((q11EdgeS001G026082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (584512618650000000000) (24562618063049837590981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082F02AtanRatio = N3.frac (584512618650000000000) (24562618063049837590981) := rfl
  have hInt35 : (24562618063049837590981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24562618063049837590981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (584512618650000000000 : Int) * 24562618063049837590981 = (584512618650000000000 : Int) * 24562618063049837590981 := rfl
  have hBridge38 : ((q11EdgeS001G026082F02AtanReduced - ((q11EdgeS001G026082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082F02AtanReduced * ((q11EdgeS001G026082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082F02AtanDown_exact : rdn q11EdgeS001G026082F02AtanRatio = q11EdgeS001G026082F02AtanDown := by
  have hBridge1 : q11EdgeS001G026082F02AtanRatio = N3.frac (584512618650000000000) (24562618063049837590981) := rfl
  have hInt2 : 0 < (24562618063049837590981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26164898999 : Int) * 24562618063049837590981 ≤ (584512618650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16761821151028661671981 rfl
  have hInt4 : (584512618650000000000 : Int) * 1099511627776 < ((26164898999 : Int)+1) * 24562618063049837590981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7800796912021175918999 rfl
  have hBridge5 : (rdn q11EdgeS001G026082F02AtanRatio) = N3.frac (26164898999) 1099511627776 := root129_rdn_cert (26164898999 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26164898999 : Int) * 1099511627776 = (26164898999 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082F02AtanRatio) = q11EdgeS001G026082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082F02AtanUp_exact : rup q11EdgeS001G026082F02AtanRatio = q11EdgeS001G026082F02AtanUp := by
  have hBridge1 : q11EdgeS001G026082F02AtanRatio = N3.frac (584512618650000000000) (24562618063049837590981) := rfl
  have hInt2 : 0 < (24562618063049837590981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26164899000 : Int)-1) * 24562618063049837590981 < (584512618650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16761821151028661671980 rfl
  have hInt4 : (584512618650000000000 : Int) * 1099511627776 ≤ (26164899000 : Int) * 24562618063049837590981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7800796912021175919000 rfl
  have hBridge5 : (rup q11EdgeS001G026082F02AtanRatio) = N3.frac (26164899000) 1099511627776 := root129_rup_cert (26164899000 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082F02AtanUp = N3.frac (3270612375) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26164899000 : Int) * 137438953472 = (3270612375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082F02AtanRatio) = q11EdgeS001G026082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082F02AtanH0 : Rat := ((8945807443700085698677652710218018804240698273095863538550048848047104175641644729804807407427045304571507237695189975333653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G026082F02AtanH1 : Rat := ((2466227121661850117578951926438438827824590692022270428304999339125298064070919997026381251294440187 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G026082F02AtanH2 : Rat := ((1223929963237450325298021848387530063712532100936409035048726192499257519093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G026082F02AtanH3 : Rat := ((144624963884592752704858260089328860969275639327135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G026082F02AtanH4 : Rat := ((13292022598304270080949927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G026082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082F02AtanP1 : Rat := ((684601939627871202001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G026082F02AtanP2 : Rat := ((468679815742243406058512806180180546404001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G026082F02AtanP3 : Rat := ((320859110921573119261311783921557546793060063011816066025606001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G026082F02AtanP4 : Rat := ((219660769684183230023872596188658075421466073282402883280699645576056357692308808001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G026082F02AtanP5 : Rat := ((150380188985942928399699141432734887135401153169920326582621508484981947201525362713851247731467396010001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G026082F02AtanP6 : Rat := ((102950569061382362541513726988190521103980739877434845734095315260756632604261322717788114022365220948797606396279799287212001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G026082F02AtanH6_exact : hsum (-q11EdgeS001G026082F02AtanDown ^ 2) 6 0 = q11EdgeS001G026082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26164898999 : Int) * (26164898999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02AtanDown ^ 2) = (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) := pow_two q11EdgeS001G026082F02AtanDown
  have hBridge8 : (q11EdgeS001G026082F02AtanDown ^ 2) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F02AtanDown ^ 2)) = N3.frac (-684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082F02AtanH5_exact : hsum (-q11EdgeS001G026082F02AtanDown ^ 2) 5 1 = q11EdgeS001G026082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26164898999 : Int) * (26164898999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02AtanDown ^ 2) = (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) := pow_two q11EdgeS001G026082F02AtanDown
  have hBridge8 : (q11EdgeS001G026082F02AtanDown ^ 2) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F02AtanDown ^ 2)) = N3.frac (-684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-684601939627871202001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH6)) = q11EdgeS001G026082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F02AtanDown ^ 2) 5 0 q11EdgeS001G026082F02AtanH6 q11EdgeS001G026082F02AtanH5 q11EdgeS001G026082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ff8cf81494e02534 : q11EdgeS001G026082F02AtanH4 = N3.frac (13292022598304270080949927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanH4_exact : hsum (-q11EdgeS001G026082F02AtanDown ^ 2) 4 2 = q11EdgeS001G026082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26164898999 : Int) * (26164898999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02AtanDown ^ 2) = (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) := pow_two q11EdgeS001G026082F02AtanDown
  have hBridge8 : (q11EdgeS001G026082F02AtanDown ^ 2) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F02AtanDown ^ 2)) = N3.frac (-684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F02AtanH4 = N3.frac (13292022598304270080949927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff8cf81494e02534
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-684601939627871202001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-684601939627871202001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH5) = N3.frac (-684601939627871202001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-684601939627871202001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292022598304270080949927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH5)) = N3.frac (13292022598304270080949927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292022598304270080949927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292022598304270080949927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH5)) = q11EdgeS001G026082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F02AtanDown ^ 2) 4 1 q11EdgeS001G026082F02AtanH5 q11EdgeS001G026082F02AtanH4 q11EdgeS001G026082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_477a3ab6e12154bc : q11EdgeS001G026082F02AtanH3 = N3.frac (144624963884592752704858260089328860969275639327135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanH3_exact : hsum (-q11EdgeS001G026082F02AtanDown ^ 2) 3 3 = q11EdgeS001G026082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26164898999 : Int) * (26164898999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02AtanDown ^ 2) = (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) := pow_two q11EdgeS001G026082F02AtanDown
  have hBridge8 : (q11EdgeS001G026082F02AtanDown ^ 2) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F02AtanDown ^ 2)) = N3.frac (-684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F02AtanH3 = N3.frac (144624963884592752704858260089328860969275639327135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_477a3ab6e12154bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F02AtanH4 = N3.frac (13292022598304270080949927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff8cf81494e02534
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-684601939627871202001 : Int) * (13292022598304270080949927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9099744452376599615219764226165425237383203927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH4) = N3.frac (-9099744452376599615219764226165425237383203927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9099744452376599615219764226165425237383203927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144624963884592752704858260089328860969275639327135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH4)) = N3.frac (144624963884592752704858260089328860969275639327135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144624963884592752704858260089328860969275639327135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144624963884592752704858260089328860969275639327135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH4)) = q11EdgeS001G026082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F02AtanDown ^ 2) 3 2 q11EdgeS001G026082F02AtanH4 q11EdgeS001G026082F02AtanH3 q11EdgeS001G026082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a47565c5a179f6a3 : q11EdgeS001G026082F02AtanH2 = N3.frac (1223929963237450325298021848387530063712532100936409035048726192499257519093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanH2_exact : hsum (-q11EdgeS001G026082F02AtanDown ^ 2) 2 4 = q11EdgeS001G026082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26164898999 : Int) * (26164898999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02AtanDown ^ 2) = (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) := pow_two q11EdgeS001G026082F02AtanDown
  have hBridge8 : (q11EdgeS001G026082F02AtanDown ^ 2) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F02AtanDown ^ 2)) = N3.frac (-684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F02AtanH2 = N3.frac (1223929963237450325298021848387530063712532100936409035048726192499257519093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a47565c5a179f6a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F02AtanH3 = N3.frac (144624963884592752704858260089328860969275639327135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_477a3ab6e12154bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-684601939627871202001 : Int) * (144624963884592752704858260089328860969275639327135 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-99010530794003020640663925462493551182847919678980585909380999305597135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH3) = N3.frac (-99010530794003020640663925462493551182847919678980585909380999305597135) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-99010530794003020640663925462493551182847919678980585909380999305597135 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223929963237450325298021848387530063712532100936409035048726192499257519093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH3)) = N3.frac (1223929963237450325298021848387530063712532100936409035048726192499257519093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223929963237450325298021848387530063712532100936409035048726192499257519093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223929963237450325298021848387530063712532100936409035048726192499257519093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH3)) = q11EdgeS001G026082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F02AtanDown ^ 2) 2 3 q11EdgeS001G026082F02AtanH3 q11EdgeS001G026082F02AtanH2 q11EdgeS001G026082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_99fe4993624c016e : q11EdgeS001G026082F02AtanH1 = N3.frac (2466227121661850117578951926438438827824590692022270428304999339125298064070919997026381251294440187) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanH1_exact : hsum (-q11EdgeS001G026082F02AtanDown ^ 2) 1 5 = q11EdgeS001G026082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26164898999 : Int) * (26164898999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02AtanDown ^ 2) = (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) := pow_two q11EdgeS001G026082F02AtanDown
  have hBridge8 : (q11EdgeS001G026082F02AtanDown ^ 2) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F02AtanDown ^ 2)) = N3.frac (-684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F02AtanH1 = N3.frac (2466227121661850117578951926438438827824590692022270428304999339125298064070919997026381251294440187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99fe4993624c016e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F02AtanH2 = N3.frac (1223929963237450325298021848387530063712532100936409035048726192499257519093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a47565c5a179f6a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-684601939627871202001 : Int) * (1223929963237450325298021848387530063712532100936409035048726192499257519093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-837904826801027587298144187393864541533031299663520983833717909365719205719838250139959117305093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH2) = N3.frac (-837904826801027587298144187393864541533031299663520983833717909365719205719838250139959117305093) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-837904826801027587298144187393864541533031299663520983833717909365719205719838250139959117305093 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466227121661850117578951926438438827824590692022270428304999339125298064070919997026381251294440187 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH2)) = N3.frac (2466227121661850117578951926438438827824590692022270428304999339125298064070919997026381251294440187) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466227121661850117578951926438438827824590692022270428304999339125298064070919997026381251294440187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466227121661850117578951926438438827824590692022270428304999339125298064070919997026381251294440187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH2)) = q11EdgeS001G026082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F02AtanDown ^ 2) 1 4 q11EdgeS001G026082F02AtanH2 q11EdgeS001G026082F02AtanH1 q11EdgeS001G026082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_791d6339e274406e : q11EdgeS001G026082F02AtanH0 = N3.frac (8945807443700085698677652710218018804240698273095863538550048848047104175641644729804807407427045304571507237695189975333653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanH0_exact : hsum (-q11EdgeS001G026082F02AtanDown ^ 2) 0 6 = q11EdgeS001G026082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26164898999 : Int) * (26164898999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F02AtanDown ^ 2) = (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) := pow_two q11EdgeS001G026082F02AtanDown
  have hBridge8 : (q11EdgeS001G026082F02AtanDown ^ 2) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F02AtanDown ^ 2)) = N3.frac (-684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F02AtanH0 = N3.frac (8945807443700085698677652710218018804240698273095863538550048848047104175641644729804807407427045304571507237695189975333653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_791d6339e274406e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F02AtanH1 = N3.frac (2466227121661850117578951926438438827824590692022270428304999339125298064070919997026381251294440187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99fe4993624c016e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-684601939627871202001 : Int) * (2466227121661850117578951926438438827824590692022270428304999339125298064070919997026381251294440187 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1688383871052564480107220772417340311732299057395933408185822366239834646710009586913741688632281353897253190380089214187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH1) = N3.frac (-1688383871052564480107220772417340311732299057395933408185822366239834646710009586913741688632281353897253190380089214187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1688383871052564480107220772417340311732299057395933408185822366239834646710009586913741688632281353897253190380089214187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945807443700085698677652710218018804240698273095863538550048848047104175641644729804807407427045304571507237695189975333653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH1)) = N3.frac (8945807443700085698677652710218018804240698273095863538550048848047104175641644729804807407427045304571507237695189975333653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945807443700085698677652710218018804240698273095863538550048848047104175641644729804807407427045304571507237695189975333653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945807443700085698677652710218018804240698273095863538550048848047104175641644729804807407427045304571507237695189975333653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082F02AtanDown ^ 2)) * q11EdgeS001G026082F02AtanH1)) = q11EdgeS001G026082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F02AtanDown ^ 2) 0 5 q11EdgeS001G026082F02AtanH1 q11EdgeS001G026082F02AtanH0 q11EdgeS001G026082F02AtanH1_exact hBridge33
theorem q11EdgeS001G026082F02AtanP0_exact : (q11EdgeS001G026082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G026082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9b79721cbe12fbb5 : q11EdgeS001G026082F02AtanP1 = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanP1_exact : (q11EdgeS001G026082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G026082F02AtanP1 = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b79721cbe12fbb5
  have hBridge2 : q11EdgeS001G026082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26164898999 : Int) * (26164898999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F02AtanDown ^ 2) = (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) := pow_two q11EdgeS001G026082F02AtanDown
  have hBridge10 : (q11EdgeS001G026082F02AtanDown ^ 2) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (684601939627871202001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F02AtanP0 * (q11EdgeS001G026082F02AtanDown ^ 2)) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (684601939627871202001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (684601939627871202001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F02AtanP0 * (q11EdgeS001G026082F02AtanDown ^ 2)) = q11EdgeS001G026082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F02AtanDown ^ 2) 0 q11EdgeS001G026082F02AtanP0 q11EdgeS001G026082F02AtanP1 q11EdgeS001G026082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a92733a946717e2b : q11EdgeS001G026082F02AtanP2 = N3.frac (468679815742243406058512806180180546404001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanP2_exact : (q11EdgeS001G026082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G026082F02AtanP2 = N3.frac (468679815742243406058512806180180546404001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a92733a946717e2b
  have hBridge2 : q11EdgeS001G026082F02AtanP1 = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b79721cbe12fbb5
  have hBridge3 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26164898999 : Int) * (26164898999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F02AtanDown ^ 2) = (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) := pow_two q11EdgeS001G026082F02AtanDown
  have hBridge10 : (q11EdgeS001G026082F02AtanDown ^ 2) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (684601939627871202001 : Int) * (684601939627871202001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (468679815742243406058512806180180546404001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F02AtanP1 * (q11EdgeS001G026082F02AtanDown ^ 2)) = N3.frac (468679815742243406058512806180180546404001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (468679815742243406058512806180180546404001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (468679815742243406058512806180180546404001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F02AtanP1 * (q11EdgeS001G026082F02AtanDown ^ 2)) = q11EdgeS001G026082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F02AtanDown ^ 2) 1 q11EdgeS001G026082F02AtanP1 q11EdgeS001G026082F02AtanP2 q11EdgeS001G026082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_295a67d061a7ed3a : q11EdgeS001G026082F02AtanP3 = N3.frac (320859110921573119261311783921557546793060063011816066025606001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanP3_exact : (q11EdgeS001G026082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G026082F02AtanP3 = N3.frac (320859110921573119261311783921557546793060063011816066025606001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_295a67d061a7ed3a
  have hBridge2 : q11EdgeS001G026082F02AtanP2 = N3.frac (468679815742243406058512806180180546404001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a92733a946717e2b
  have hBridge3 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26164898999 : Int) * (26164898999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F02AtanDown ^ 2) = (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) := pow_two q11EdgeS001G026082F02AtanDown
  have hBridge10 : (q11EdgeS001G026082F02AtanDown ^ 2) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (468679815742243406058512806180180546404001 : Int) * (684601939627871202001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (320859110921573119261311783921557546793060063011816066025606001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F02AtanP2 * (q11EdgeS001G026082F02AtanDown ^ 2)) = N3.frac (320859110921573119261311783921557546793060063011816066025606001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (320859110921573119261311783921557546793060063011816066025606001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (320859110921573119261311783921557546793060063011816066025606001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F02AtanP2 * (q11EdgeS001G026082F02AtanDown ^ 2)) = q11EdgeS001G026082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F02AtanDown ^ 2) 2 q11EdgeS001G026082F02AtanP2 q11EdgeS001G026082F02AtanP3 q11EdgeS001G026082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0bf5c764e4c2bd67 : q11EdgeS001G026082F02AtanP4 = N3.frac (219660769684183230023872596188658075421466073282402883280699645576056357692308808001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanP4_exact : (q11EdgeS001G026082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G026082F02AtanP4 = N3.frac (219660769684183230023872596188658075421466073282402883280699645576056357692308808001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0bf5c764e4c2bd67
  have hBridge2 : q11EdgeS001G026082F02AtanP3 = N3.frac (320859110921573119261311783921557546793060063011816066025606001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_295a67d061a7ed3a
  have hBridge3 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26164898999 : Int) * (26164898999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F02AtanDown ^ 2) = (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) := pow_two q11EdgeS001G026082F02AtanDown
  have hBridge10 : (q11EdgeS001G026082F02AtanDown ^ 2) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (320859110921573119261311783921557546793060063011816066025606001 : Int) * (684601939627871202001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (219660769684183230023872596188658075421466073282402883280699645576056357692308808001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F02AtanP3 * (q11EdgeS001G026082F02AtanDown ^ 2)) = N3.frac (219660769684183230023872596188658075421466073282402883280699645576056357692308808001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219660769684183230023872596188658075421466073282402883280699645576056357692308808001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (219660769684183230023872596188658075421466073282402883280699645576056357692308808001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F02AtanP3 * (q11EdgeS001G026082F02AtanDown ^ 2)) = q11EdgeS001G026082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F02AtanDown ^ 2) 3 q11EdgeS001G026082F02AtanP3 q11EdgeS001G026082F02AtanP4 q11EdgeS001G026082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f49f327c09831bfd : q11EdgeS001G026082F02AtanP5 = N3.frac (150380188985942928399699141432734887135401153169920326582621508484981947201525362713851247731467396010001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanP5_exact : (q11EdgeS001G026082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G026082F02AtanP5 = N3.frac (150380188985942928399699141432734887135401153169920326582621508484981947201525362713851247731467396010001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f49f327c09831bfd
  have hBridge2 : q11EdgeS001G026082F02AtanP4 = N3.frac (219660769684183230023872596188658075421466073282402883280699645576056357692308808001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0bf5c764e4c2bd67
  have hBridge3 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26164898999 : Int) * (26164898999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F02AtanDown ^ 2) = (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) := pow_two q11EdgeS001G026082F02AtanDown
  have hBridge10 : (q11EdgeS001G026082F02AtanDown ^ 2) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219660769684183230023872596188658075421466073282402883280699645576056357692308808001 : Int) * (684601939627871202001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (150380188985942928399699141432734887135401153169920326582621508484981947201525362713851247731467396010001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F02AtanP4 * (q11EdgeS001G026082F02AtanDown ^ 2)) = N3.frac (150380188985942928399699141432734887135401153169920326582621508484981947201525362713851247731467396010001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150380188985942928399699141432734887135401153169920326582621508484981947201525362713851247731467396010001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (150380188985942928399699141432734887135401153169920326582621508484981947201525362713851247731467396010001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F02AtanP4 * (q11EdgeS001G026082F02AtanDown ^ 2)) = q11EdgeS001G026082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F02AtanDown ^ 2) 4 q11EdgeS001G026082F02AtanP4 q11EdgeS001G026082F02AtanP5 q11EdgeS001G026082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_89269baae2dd2d30 : q11EdgeS001G026082F02AtanP6 = N3.frac (102950569061382362541513726988190521103980739877434845734095315260756632604261322717788114022365220948797606396279799287212001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanP6_exact : (q11EdgeS001G026082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G026082F02AtanP6 = N3.frac (102950569061382362541513726988190521103980739877434845734095315260756632604261322717788114022365220948797606396279799287212001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_89269baae2dd2d30
  have hBridge2 : q11EdgeS001G026082F02AtanP5 = N3.frac (150380188985942928399699141432734887135401153169920326582621508484981947201525362713851247731467396010001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f49f327c09831bfd
  have hBridge3 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26164898999 : Int) * (26164898999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (684601939627871202001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F02AtanDown ^ 2) = (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanDown) := pow_two q11EdgeS001G026082F02AtanDown
  have hBridge10 : (q11EdgeS001G026082F02AtanDown ^ 2) = N3.frac (684601939627871202001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150380188985942928399699141432734887135401153169920326582621508484981947201525362713851247731467396010001 : Int) * (684601939627871202001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (102950569061382362541513726988190521103980739877434845734095315260756632604261322717788114022365220948797606396279799287212001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F02AtanP5 * (q11EdgeS001G026082F02AtanDown ^ 2)) = N3.frac (102950569061382362541513726988190521103980739877434845734095315260756632604261322717788114022365220948797606396279799287212001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102950569061382362541513726988190521103980739877434845734095315260756632604261322717788114022365220948797606396279799287212001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (102950569061382362541513726988190521103980739877434845734095315260756632604261322717788114022365220948797606396279799287212001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F02AtanP5 * (q11EdgeS001G026082F02AtanDown ^ 2)) = q11EdgeS001G026082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F02AtanDown ^ 2) 5 q11EdgeS001G026082F02AtanP5 q11EdgeS001G026082F02AtanP6 q11EdgeS001G026082F02AtanP5_exact hBridge19
def q11EdgeS001G026082F02AtanSeries : QI := ⟨((3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401 : Rat) / (45045 * 2 ^ 520)), ((3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G026082F02AtanShifted : QI := ⟨((3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401 : Rat) / (45045 * 2 ^ 520)), ((3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G026082F02AtanPositive : QI := ⟨((4562111022783078664381502317199081594568922587320792859020572752054913992132891071506942544059977473463218024679334477892170544715876367971526068871810554225322674406634280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4562111022785760762088119923874550233845668538472158905746565906735079815499059296477155768000573633897069730607193634975737757924367317606112357848109976345080011838750468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G026082F02AtanValue : QI := ⟨((850474432235 : Rat) / 549755813888), ((212618608059 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_371ec4f66905d316 : q11EdgeS001G026082F02AtanSeries.lo = N3.frac (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3860bda4d9c52da0 : q11EdgeS001G026082F02AtanSeries.hi = N3.frac (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanSeries_exact : atser q11EdgeS001G026082F02AtanRatio = q11EdgeS001G026082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082F02AtanRatio q11EdgeS001G026082F02AtanDown q11EdgeS001G026082F02AtanUp q11EdgeS001G026082F02AtanH0 q11EdgeS001G026082F02AtanP6 q11EdgeS001G026082F02AtanSeries
    q11EdgeS001G026082F02AtanDown_exact q11EdgeS001G026082F02AtanUp_exact q11EdgeS001G026082F02AtanH0_exact q11EdgeS001G026082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F02AtanDown = N3.frac (26164898999) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082F02AtanUp = N3.frac (3270612375) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G026082F02AtanH0 = N3.frac (8945807443700085698677652710218018804240698273095863538550048848047104175641644729804807407427045304571507237695189975333653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_791d6339e274406e
  have hBridge7 : q11EdgeS001G026082F02AtanP6 = N3.frac (102950569061382362541513726988190521103980739877434845734095315260756632604261322717788114022365220948797606396279799287212001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_89269baae2dd2d30
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26164898999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26164898999 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26164898999 : Int) * (8945807443700085698677652710218018804240698273095863538550048848047104175641644729804807407427045304571507237695189975333653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (234066148228915121153545131021253077282840623200786988530848771015668779150094790373583430799975682855110679847492131252722332070713347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanH0) = N3.frac (234066148228915121153545131021253077282840623200786988530848771015668779150094790373583430799975682855110679847492131252722332070713347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26164898999 : Int) * (102950569061382362541513726988190521103980739877434845734095315260756632604261322717788114022365220948797606396279799287212001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2693691241380643747218707611218065450454834035734374377835749934436760640409847845913070184077881633215608321851617317693894198465686999 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanP6) = N3.frac (2693691241380643747218707611218065450454834035734374377835749934436760640409847845913070184077881633215608321851617317693894198465686999) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2693691241380643747218707611218065450454834035734374377835749934436760640409847845913070184077881633215608321851617317693894198465686999 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2693691241380643747218707611218065450454834035734374377835749934436760640409847845913070184077881633215608321851617317693894198465686999 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanP6) / (13 : Rat)) = N3.frac (2693691241380643747218707611218065450454834035734374377835749934436760640409847845913070184077881633215608321851617317693894198465686999) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((234066148228915121153545131021253077282840623200786988530848771015668779150094790373583430799975682855110679847492131252722332070713347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2693691241380643747218707611218065450454834035734374377835749934436760640409847845913070184077881633215608321851617317693894198465686999 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanH0) - ((q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanP6) / (13 : Rat))) = N3.frac (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((234066148228915121153545131021253077282840623200786988530848771015668779150094790373583430799975682855110679847492131252722332070713347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2693691241380643747218707611218065450454834035734374377835749934436760640409847845913070184077881633215608321851617317693894198465686999 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3678591931191846445859462961296087371181207700648007973283244081303536614680532921058890305783504645604076226826462184617610282170976041565972947584478410355471 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanH0) + ((q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanP6) / (13 : Rat))) = N3.frac (3678591931191846445859462961296087371181207700648007973283244081303536614680532921058890305783504645604076226826462184617610282170976041565972947584478410355471) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3270612375 : Int) * 1099511627776 - (26164898999 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G026082F02AtanUp - q11EdgeS001G026082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3678591931191846445859462961296087371181207700648007973283244081303536614680532921058890305783504645604076226826462184617610282170976041565972947584478410355471 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanH0) + ((q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G026082F02AtanUp - q11EdgeS001G026082F02AtanDown)) = N3.frac (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082F02AtanSeries.lo = N3.frac (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_371ec4f66905d316
  have hBridge52 : q11EdgeS001G026082F02AtanSeries.hi = N3.frac (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3860bda4d9c52da0
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanH0) - ((q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanP6) / (13 : Rat))) = q11EdgeS001G026082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanH0) + ((q11EdgeS001G026082F02AtanDown * q11EdgeS001G026082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G026082F02AtanUp - q11EdgeS001G026082F02AtanDown)) = q11EdgeS001G026082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0f6b5f1e2d95b74f : q11EdgeS001G026082F02AtanShifted.lo = N3.frac (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43bdad200eb80df6 : q11EdgeS001G026082F02AtanShifted.hi = N3.frac (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanShifted_exact : atanS q11EdgeS001G026082F02AtanReduced = q11EdgeS001G026082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082F02AtanReduced q11EdgeS001G026082F02AtanRatio q11EdgeS001G026082F02AtanIndex q11EdgeS001G026082F02AtanSeries q11EdgeS001G026082F02AtanShifted
    q11EdgeS001G026082F02AtanIndex_exact q11EdgeS001G026082F02AtanRatio_exact q11EdgeS001G026082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F02AtanSeries.lo = N3.frac (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_371ec4f66905d316
  have hBridge5 : q11EdgeS001G026082F02AtanSeries.hi = N3.frac (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3860bda4d9c52da0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082F02AtanSeries.lo) = N3.frac (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082F02AtanSeries.hi) = N3.frac (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082F02AtanShifted.lo = N3.frac (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f6b5f1e2d95b74f
  have hBridge17 : q11EdgeS001G026082F02AtanShifted.hi = N3.frac (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43bdad200eb80df6
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082F02AtanSeries.lo) = q11EdgeS001G026082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082F02AtanSeries.hi) = q11EdgeS001G026082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_77776fff1e6542d9 : q11EdgeS001G026082F02AtanPositive.lo = N3.frac (4562111022783078664381502317199081594568922587320792859020572752054913992132891071506942544059977473463218024679334477892170544715876367971526068871810554225322674406634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf06cb8e492767bf : q11EdgeS001G026082F02AtanPositive.hi = N3.frac (4562111022785760762088119923874550233845668538472158905746565906735079815499059296477155768000573633897069730607193634975737757924367317606112357848109976345080011838750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F02AtanPositive_exact : atanP q11EdgeS001G026082F02AtanMagnitude = q11EdgeS001G026082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082F02AtanMagnitude q11EdgeS001G026082F02AtanReduced q11EdgeS001G026082F02AtanShifted q11EdgeS001G026082F02AtanPositive
    q11EdgeS001G026082F02AtanReduced_exact q11EdgeS001G026082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F02AtanMagnitude = N3.frac (24562618063049837590981) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (1 : Int) * 584512618650000000000 < (24562618063049837590981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23978105444399837590980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082F02AtanShifted.lo = N3.frac (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f6b5f1e2d95b74f
  have hBridge24 : q11EdgeS001G026082F02AtanShifted.hi = N3.frac (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43bdad200eb80df6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3678591931332465609308446831358671418397240876890453576619587706793987339926857791034026648141823834016571222667356588729974043499301495630446488396100251333391 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4562111022783078664381502317199081594568922587320792859020572752054913992132891071506942544059977473463218024679334477892170544715876367971526068871810554225322674406634280557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082F02AtanShifted.hi) = N3.frac (4562111022783078664381502317199081594568922587320792859020572752054913992132891071506942544059977473463218024679334477892170544715876367971526068871810554225322674406634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3678591931191846445840795680993319510012982056902266779711592081435897400242131174013243554545464400031898650450802464899426116500544333554354260789111199452401 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4562111022785760762088119923874550233845668538472158905746565906735079815499059296477155768000573633897069730607193634975737757924367317606112357848109976345080011838750468499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082F02AtanShifted.lo) = N3.frac (4562111022785760762088119923874550233845668538472158905746565906735079815499059296477155768000573633897069730607193634975737757924367317606112357848109976345080011838750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082F02AtanPositive.lo = N3.frac (4562111022783078664381502317199081594568922587320792859020572752054913992132891071506942544059977473463218024679334477892170544715876367971526068871810554225322674406634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77776fff1e6542d9
  have hBridge46 : q11EdgeS001G026082F02AtanPositive.hi = N3.frac (4562111022785760762088119923874550233845668538472158905746565906735079815499059296477155768000573633897069730607193634975737757924367317606112357848109976345080011838750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf06cb8e492767bf
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4562111022783078664381502317199081594568922587320792859020572752054913992132891071506942544059977473463218024679334477892170544715876367971526068871810554225322674406634280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4562111022783078664381502317199081594568922587320792859020572752054913992132891071506942544059977473463218024679334477892170544715876367971526068871810554225322674406634280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082F02AtanShifted.hi) = q11EdgeS001G026082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4562111022785760762088119923874550233845668538472158905746565906735079815499059296477155768000573633897069730607193634975737757924367317606112357848109976345080011838750468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4562111022785760762088119923874550233845668538472158905746565906735079815499059296477155768000573633897069730607193634975737757924367317606112357848109976345080011838750468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082F02AtanShifted.lo) = q11EdgeS001G026082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082F02AtanValue_exact : atanI q11EdgeS001G026082F02AtanArgument = q11EdgeS001G026082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082F02AtanArgument q11EdgeS001G026082F02AtanMagnitude q11EdgeS001G026082F02AtanPositive q11EdgeS001G026082F02AtanValue
    q11EdgeS001G026082F02AtanMagnitude_exact q11EdgeS001G026082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F02AtanArgument = N3.frac (24562618063049837590981) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (0 : Int) * 584512618650000000000 ≤ (24562618063049837590981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24562618063049837590981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082F02AtanPositive.lo = N3.frac (4562111022783078664381502317199081594568922587320792859020572752054913992132891071506942544059977473463218024679334477892170544715876367971526068871810554225322674406634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77776fff1e6542d9
  have hBridge10 : q11EdgeS001G026082F02AtanPositive.hi = N3.frac (4562111022785760762088119923874550233845668538472158905746565906735079815499059296477155768000573633897069730607193634975737757924367317606112357848109976345080011838750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf06cb8e492767bf
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700948864470 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4562111022783078664381502317199081594568922587320792859020572752054913992132891071506942544059977473463218024679334477892170544715876367971526068871810554225322674406634280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 399132502556320557563132204021671745062728102055966497044977907051753468298607795191715213222204317744829154349570950143903200018135656115844528025316767680112748749737951232 rfl
  have hInt13 : (4562111022783078664381502317199081594568922587320792859020572752054913992132891071506942544059977473463218024679334477892170544715876367971526068871810554225322674406634280557 : Int) * 1099511627776 < ((1700948864470 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2549865096097313653131750393850312331169244717224230571800519286466053468882363511302622812954202737432404659380947917828300626404052494485899142479952070719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G026082F02AtanPositive.lo) = N3.frac (1700948864470) 1099511627776 := root129_rdn_cert (1700948864470 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700948864472 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4562111022785760762088119923874550233845668538472158905746565906735079815499059296477155768000573633897069730607193634975737757924367317606112357848109976345080011838750468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 399132519160087549794096944964395763686618684490578380821957824472867255965347457423074673525732820702485572439319537743631070883950486176203157182578419385878453218101428223 rfl
  have hInt17 : (4562111022785760762088119923874550233845668538472158905746565906735079815499059296477155768000573633897069730607193634975737757924367317606112357848109976345080011838750468499 : Int) * 1099511627776 ≤ (1700948864472 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2549865079493546660900785652907588312545354134789618688023539369044939681215623849071263352650674234474748241291199330228572755538237664425540513322690419014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G026082F02AtanPositive.hi) = N3.frac (1700948864472) 1099511627776 := root129_rup_cert (1700948864472 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082F02AtanValue.lo = N3.frac (850474432235) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G026082F02AtanValue.hi = N3.frac (212618608059) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700948864470 : Int) * 549755813888 = (850474432235 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082F02AtanPositive.lo) = q11EdgeS001G026082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700948864472 : Int) * 137438953472 = (212618608059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082F02AtanPositive.hi) = q11EdgeS001G026082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082F02 : EV := ⟨⟨((843498137505 : Rat) / 274877906944), ((421749068767 : Rat) / 137438953472)⟩, ⟨((3495277588045 : Rat) / 2199023255552), ((873819397023 : Rat) / 549755813888)⟩, ⟨((850474432235 : Rat) / 549755813888), ((212618608059 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G026082F02AtU_exact : edge q11EdgeS001G026082F02U q11EdgeS001G026082Y = q11EdgeS001G026082F02 := by
  refine q11Edge082_exact q11EdgeS001G026082F02U q11EdgeS001G026082Y q11EdgeS001G026082F02LogArgument q11EdgeS001G026082F02AtanArgument q11EdgeS001G026082F02LogValue q11EdgeS001G026082F02AtanValue q11EdgeS001G026082F02
    q11EdgeS001G026082F02LogArgument_exact q11EdgeS001G026082F02AtanArgument_exact q11EdgeS001G026082F02LogValue_exact q11EdgeS001G026082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F02U = N3.frac (24562618063049837590981) (5013030071942223845000) := rfl
  have hBridge5 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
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
  have hInt17 : 0 < (5013030071942223845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5013030071942223844999 rfl
  have hInt18 : (0 : Int) * 5013030071942223845000 ≤ (24562618063049837590981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24562618063049837590981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082F02LogValue.lo = N3.frac (3495277588045) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G026082F02LogValue.hi = N3.frac (873819397023) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3495277588045 : Int) * (2199023255552 : Int) = (3495277588045 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.lo) = N3.frac (3495277588045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (873819397023 : Int) * (549755813888 : Int) = (873819397023 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.hi) = N3.frac (873819397023) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082F02AtanValue.lo = N3.frac (850474432235) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G026082F02AtanValue.hi = N3.frac (212618608059) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3495277588045 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296254332493 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.lo) - (1 : Rat)) = N3.frac (1296254332493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24562618063049837590981 : Int) * (1296254332493 : Int) * (11023769708982465851282623037440000 : Int) = (31839400081599171814289135312045633 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.lo) - (1 : Rat))) = N3.frac (31839400081599171814289135312045633) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (850474432235 : Int) * (4306160042571275723157274624 : Int) = (776739121063362222160546875 : Int) * 1002606014388444769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082F02AtanValue.lo) = N3.frac (776739121063362222160546875) (4306160042571275723157274624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31839400081599171814289135312045633 : Int) * 4306160042571275723157274624 + (776739121063362222160546875 : Int) * 11023769708982465851282623037440000) * (11023769708982465851282623037440000 : Int) = (33827852231521379103020135312045633 : Int) * 11023769708982465851282623037440000 * 4306160042571275723157274624 := rfl
  have hBridge57 : ((q11EdgeS001G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F02AtanValue.lo)) = N3.frac (33827852231521379103020135312045633) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((873819397023 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324063583135 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.hi) - (1 : Rat)) = N3.frac (324063583135) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (551188485449123292564131151872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24562618063049837590981 : Int) * (324063583135 : Int) * (551188485449123292564131151872000 : Int) = (1591970004137680743162623883941087 : Int) * 5013030071942223845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.hi) - (1 : Rat))) = N3.frac (1591970004137680743162623883941087) (551188485449123292564131151872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076540010642818930789318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (212618608059 : Int) * (1076540010642818930789318656 : Int) = (194184780266068880781796875 : Int) * 1002606014388444769 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082F02AtanValue.hi) = N3.frac (194184780266068880781796875) (1076540010642818930789318656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (551188485449123292564131151872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076540010642818930789318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (551188485449123292564131151872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1591970004137680743162623883941087 : Int) * 1076540010642818930789318656 + (194184780266068880781796875 : Int) * 551188485449123292564131151872000) * (551188485449123292564131151872000 : Int) = (1691392611633908010122903883941087 : Int) * 551188485449123292564131151872000 * 1076540010642818930789318656 := rfl
  have hBridge77 : ((q11EdgeS001G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F02AtanValue.hi)) = N3.frac (1691392611633908010122903883941087) (551188485449123292564131151872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11023769708982465851282623037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3373992550020 : Int) * 11023769708982465851282623037440000 ≤ (33827852231521379103020135312045633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3082297469432384844488107473502208 rfl
  have hInt80 : (33827852231521379103020135312045633 : Int) * 1099511627776 < ((3373992550020 : Int)+1) * 11023769708982465851282623037440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7941472239550081006794515563937791 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F02AtanValue.lo))) = N3.frac (3373992550020) 1099511627776 := root129_rdn_cert (3373992550020 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (551188485449123292564131151872000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3373992550136 : Int)-1) * 551188485449123292564131151872000 < (1691392611633908010122903883941087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362152527998587116852894354112511 rfl
  have hInt84 : (1691392611633908010122903883941087 : Int) * 1099511627776 ≤ (3373992550136 : Int) * 551188485449123292564131151872000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189035957450536175711236797759488 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F02AtanValue.hi))) = N3.frac (3373992550136) 1099511627776 := root129_rup_cert (3373992550136 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082F02.g.lo = N3.frac (843498137505) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3373992550020 : Int) * 274877906944 = (843498137505 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F02AtanValue.lo))) = q11EdgeS001G026082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082F02.g.hi = N3.frac (421749068767) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3373992550136 : Int) * 137438953472 = (421749068767 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F02AtanValue.hi))) = q11EdgeS001G026082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082F02.l.lo = N3.frac (3495277588045) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3495277588045 : Int) * 2199023255552 = (3495277588045 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.lo) = q11EdgeS001G026082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082F02.l.hi = N3.frac (873819397023) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (873819397023 : Int) * 549755813888 = (873819397023 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F02LogValue.hi) = q11EdgeS001G026082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082F02.a.lo = N3.frac (850474432235) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850474432235 : Int) * 549755813888 = (850474432235 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G026082F02AtanValue.lo = q11EdgeS001G026082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082F02.a.hi = N3.frac (212618608059) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (212618608059 : Int) * 137438953472 = (212618608059 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G026082F02AtanValue.hi = q11EdgeS001G026082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082F02_exact : edge (q11EdgeS001G026082X + frequencyEdge 2) q11EdgeS001G026082Y = q11EdgeS001G026082F02 := by
  rw [q11EdgeS001G026082F02U_exact]
  exact q11EdgeS001G026082F02AtU_exact

end Li2Lean.P0.Q11Data
end
