/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G000.Coordinates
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
def q11EdgeS002G000082P02U : Rat := ((148743360763039459181 : Rat) / 78423583877207845000)
def q11EdgeS002G000082P02LogArgument : Rat := ((22246915785963836209285355087232965190761 : Rat) / 6150258508145454250710873329544025000000)
def q11EdgeS002G000082P02AtanArgument : Rat := ((148743360763039459181 : Rat) / 11060217668750000000)
theorem q11EdgeS002G000082P02U_exact : q11EdgeS002G000082X - pinnedEdge 2 = q11EdgeS002G000082P02U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 32 - (16 : Int) * 78423583877207845000) * (78423583877207845000 : Int) = (148743360763039459181 : Int) * 78423583877207845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G000082X - pinnedEdge 2) = N3.frac (148743360763039459181) (78423583877207845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082P02U = N3.frac (148743360763039459181) (78423583877207845000) := rfl
  have hInt9 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148743360763039459181 : Int) * 78423583877207845000 = (148743360763039459181 : Int) * 78423583877207845000 := rfl
  have hBridge12 : (q11EdgeS002G000082X - pinnedEdge 2) = q11EdgeS002G000082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082P02LogArgument_exact : q11EdgeS002G000082P02U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082P02LogArgument := by
  have hBridge1 : q11EdgeS002G000082P02U = N3.frac (148743360763039459181) (78423583877207845000) := rfl
  have hInt2 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148743360763039459181 : Int) * (148743360763039459181 : Int) * (6150258508145454250710873329544025000000 : Int) = (22124587371083706524558792587232965190761 : Int) * 78423583877207845000 * 78423583877207845000 := rfl
  have hBridge6 : (q11EdgeS002G000082P02U * q11EdgeS002G000082P02U) = N3.frac (22124587371083706524558792587232965190761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02U ^ 2) = (q11EdgeS002G000082P02U * q11EdgeS002G000082P02U) := pow_two q11EdgeS002G000082P02U
  have hBridge8 : (q11EdgeS002G000082P02U ^ 2) = N3.frac (22124587371083706524558792587232965190761) (6150258508145454250710873329544025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt10 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2212043533750000 : Int) * (2212043533750000 : Int) * (246010340325818170028434933181761 : Int) = (4893136595205187389062500000000 : Int) * 15684716775441569 * 15684716775441569 := rfl
  have hBridge14 : (q11EdgeS002G000082Y * q11EdgeS002G000082Y) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G000082Y ^ 2) = (q11EdgeS002G000082Y * q11EdgeS002G000082Y) := pow_two q11EdgeS002G000082Y
  have hBridge16 : (q11EdgeS002G000082Y ^ 2) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := hBridge15.trans hBridge14
  have hInt17 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((22124587371083706524558792587232965190761 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 6150258508145454250710873329544025000000) * (6150258508145454250710873329544025000000 : Int) = (22246915785963836209285355087232965190761 : Int) * 6150258508145454250710873329544025000000 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082P02U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (22246915785963836209285355087232965190761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082P02LogArgument = N3.frac (22246915785963836209285355087232965190761) (6150258508145454250710873329544025000000) := rfl
  have hInt23 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22246915785963836209285355087232965190761 : Int) * 6150258508145454250710873329544025000000 = (22246915785963836209285355087232965190761 : Int) * 6150258508145454250710873329544025000000 := rfl
  have hBridge26 : ((q11EdgeS002G000082P02U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082P02AtanArgument_exact : q11EdgeS002G000082P02U / q11EdgeS002G000082Y = q11EdgeS002G000082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G000082P02U = N3.frac (148743360763039459181) (78423583877207845000) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148743360763039459181 : Int) * 15684716775441569 * (11060217668750000000 : Int) = (148743360763039459181 : Int) * 78423583877207845000 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082P02U / q11EdgeS002G000082Y) = N3.frac (148743360763039459181) (11060217668750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082P02AtanArgument = N3.frac (148743360763039459181) (11060217668750000000) := rfl
  have hInt10 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148743360763039459181 : Int) * 11060217668750000000 = (148743360763039459181 : Int) * 11060217668750000000 := rfl
  have hBridge13 : (q11EdgeS002G000082P02U / q11EdgeS002G000082Y) = q11EdgeS002G000082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082P02LogK : Int := 2
def q11EdgeS002G000082P02LogDown : Rat := ((497148667743 : Rat) / 549755813888)
def q11EdgeS002G000082P02LogUp : Rat := ((994297335487 : Rat) / 1099511627776)
def q11EdgeS002G000082P02LogY : Rat := ((-52607146145 : Rat) / 1046904481631)
theorem q11EdgeS002G000082P02LogK_exact : logRed q11EdgeS002G000082P02LogArgument = q11EdgeS002G000082P02LogK := by
  have hBridge1 : q11EdgeS002G000082P02LogArgument = N3.frac (22246915785963836209285355087232965190761) (6150258508145454250710873329544025000000) := rfl
  have hInt2 : (6150258508145454250710873329544025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1055397257668691025936331817596261629159 : Int) * 22246915785963836209285355087232965190761 + (3817617402747594572897086642088358576763 : Int) * 6150258508145454250710873329544025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082P02LogArgument.num = (22246915785963836209285355087232965190761 : Int) ∧ q11EdgeS002G000082P02LogArgument.den = (6150258508145454250710873329544025000000 : Nat) := N3.canonical hInt2 (-1055397257668691025936331817596261629159) (3817617402747594572897086642088358576763) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 22246915785963836209285355087232965190761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (22246915785963836209285355087232965190761 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 22246915785963836209285355087232965190761 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6150258508145454250710873329544025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6150258508145454250710873329544025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6150258508145454250710873329544025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24601034032581817002843493318176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22246915785963836209285355087232965190761 : Int) * 1 * (24601034032581817002843493318176100000000 : Int) = (22246915785963836209285355087232965190761 : Int) * 6150258508145454250710873329544025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082P02LogArgument / pow2z (2 : Int)) = N3.frac (22246915785963836209285355087232965190761) (24601034032581817002843493318176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24601034032581817002843493318176100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24601034032581817002843493318176099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (22246915785963836209285355087232965190761 : Int) * 3 ≤ (4 : Int) * 24601034032581817002843493318176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31663388772435759383517908011005504427717 rfl
  have hBridge42 : (q11EdgeS002G000082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24601034032581817002843493318176100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24601034032581817002843493318176099999999 rfl
  have hInt45 : (2 : Int) * 24601034032581817002843493318176100000000 ≤ (22246915785963836209285355087232965190761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17538679292727874622169078625346695572283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G000082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G000082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22246915785963836209285355087232965190761 : Int) - (Nat.log2 6150258508145454250710873329544025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G000082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G000082P02LogDown_exact : rdn (q11EdgeS002G000082P02LogArgument / pow2z q11EdgeS002G000082P02LogK) = q11EdgeS002G000082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G000082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P02LogArgument = N3.frac (22246915785963836209285355087232965190761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24601034032581817002843493318176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22246915785963836209285355087232965190761 : Int) * 1 * (24601034032581817002843493318176100000000 : Int) = (22246915785963836209285355087232965190761 : Int) * 6150258508145454250710873329544025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P02LogArgument / pow2z q11EdgeS002G000082P02LogK) = N3.frac (22246915785963836209285355087232965190761) (24601034032581817002843493318176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24601034032581817002843493318176100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (994297335486 : Int) * 24601034032581817002843493318176100000000 ≤ (22246915785963836209285355087232965190761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24181608321054285906938989293688866177536 rfl
  have hInt18 : (22246915785963836209285355087232965190761 : Int) * 1099511627776 < ((994297335486 : Int)+1) * 24601034032581817002843493318176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419425711527531095904504024487233822463 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082P02LogArgument / pow2z q11EdgeS002G000082P02LogK)) = N3.frac (994297335486) 1099511627776 := root129_rdn_cert (994297335486 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P02LogDown = N3.frac (497148667743) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994297335486 : Int) * 549755813888 = (497148667743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082P02LogArgument / pow2z q11EdgeS002G000082P02LogK)) = q11EdgeS002G000082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P02LogUp_exact : rup (q11EdgeS002G000082P02LogArgument / pow2z q11EdgeS002G000082P02LogK) = q11EdgeS002G000082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G000082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P02LogArgument = N3.frac (22246915785963836209285355087232965190761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24601034032581817002843493318176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22246915785963836209285355087232965190761 : Int) * 1 * (24601034032581817002843493318176100000000 : Int) = (22246915785963836209285355087232965190761 : Int) * 6150258508145454250710873329544025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P02LogArgument / pow2z q11EdgeS002G000082P02LogK) = N3.frac (22246915785963836209285355087232965190761) (24601034032581817002843493318176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24601034032581817002843493318176100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((994297335487 : Int)-1) * 24601034032581817002843493318176100000000 < (22246915785963836209285355087232965190761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24181608321054285906938989293688866177535 rfl
  have hInt18 : (22246915785963836209285355087232965190761 : Int) * 1099511627776 ≤ (994297335487 : Int) * 24601034032581817002843493318176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419425711527531095904504024487233822464 rfl
  have hBridge19 : (rup (q11EdgeS002G000082P02LogArgument / pow2z q11EdgeS002G000082P02LogK)) = N3.frac (994297335487) 1099511627776 := root129_rup_cert (994297335487 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P02LogUp = N3.frac (994297335487) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994297335487 : Int) * 1099511627776 = (994297335487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082P02LogArgument / pow2z q11EdgeS002G000082P02LogK)) = q11EdgeS002G000082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P02LogY_exact : logCoordinate q11EdgeS002G000082P02LogDown = q11EdgeS002G000082P02LogY := by
  have hBridge1 : q11EdgeS002G000082P02LogDown = N3.frac (497148667743) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((497148667743 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-52607146145 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082P02LogDown - (1 : Rat)) = N3.frac (-52607146145) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((497148667743 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1046904481631 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082P02LogDown + (1 : Rat)) = N3.frac (1046904481631) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52607146145 : Int) * 549755813888 * (1046904481631 : Int) = (-52607146145 : Int) * 549755813888 * (1046904481631 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082P02LogDown - (1 : Rat)) / (q11EdgeS002G000082P02LogDown + (1 : Rat))) = N3.frac (-52607146145) (1046904481631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082P02LogDown = ((q11EdgeS002G000082P02LogDown - (1 : Rat)) / (q11EdgeS002G000082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082P02LogDown = N3.frac (-52607146145) (1046904481631) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt23 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52607146145 : Int) * 1046904481631 = (-52607146145 : Int) * 1046904481631 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082P02LogDown = q11EdgeS002G000082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082P02LogH0 : Rat := ((1096906898295134567223681873067992830821336586736194152365133595800774989743544152775320532615871867114843397428574331871868 : Rat) / 1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093)
def q11EdgeS002G000082P02LogH1 : Rat := ((333831349602160880827856601729167975295295380742047447010605282159305914652088972005263935501114311 : Rat) / 999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013)
def q11EdgeS002G000082P02LogH2 : Rat := ((914028479747881472428189757377874972570906481941404391001498288335924768608 : Rat) / 4561898231747532111886569777559935433117775504619764940238996220597674318665)
def q11EdgeS002G000082P02LogH3 : Rat := ((119156376003157010028383780977390649876186859642479 : Rat) / 832456349927830447357954893495306225442858075283253)
def q11EdgeS002G000082P02LogH4 : Rat := ((12081006536679493475870996 : Rat) / 108504890372248208825595939)
def q11EdgeS002G000082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P02LogP1 : Rat := ((2767511825521388361025 : Rat) / 1096008993659072816420161)
def q11EdgeS002G000082P02LogP2 : Rat := ((7659121704400727534379959064262335739050625 : Rat) / 1201235714181573517111046022359749243063287265921)
def q11EdgeS002G000082P02LogP3 : Rat := ((21196709890036544902348130612329905256065050842762512458251890625 : Rat) / 1316565146247484014974479012282809648807438818072082233835208144472633281)
def q11EdgeS002G000082P02LogP4 : Rat := ((58662145282822305528080483860256614091225000134624758694613167487213237614576312890625 : Rat) / 1442967241025314982973726114028422016373946689815540378945978236446174573541244173633755367978241)
def q11EdgeS002G000082P02LogP5 : Rat := ((162348180780664459705946765600579507626114977765140334279810912110738649287416665894252443568455548837890625 : Rat) / 1581505073719164245541429335766017080091711763104684743191720541580507942376758741126337416320231160587980811761761716801)
def q11EdgeS002G000082P02LogP6 : Rat := ((449300510162373075486064744276657751770336879046019524649000394299776156599781794218506296697720225915485653743295261386962890625 : Rat) / 1733343784313658972676330631827994309131368242351547591326164419300498669961540329229448671483069862013976301360524389162612013056663146308824961)
theorem q11EdgeS002G000082P02LogH6_exact : hsum (q11EdgeS002G000082P02LogY ^ 2) 6 0 = q11EdgeS002G000082P02LogH6 := by
  have hBridge1 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt2 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge6 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge8 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082P02LogH5_exact : hsum (q11EdgeS002G000082P02LogY ^ 2) 5 1 = q11EdgeS002G000082P02LogH5 := by
  have hBridge1 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt2 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge6 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge8 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2767511825521388361025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1096008993659072816420161 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH6)) = q11EdgeS002G000082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P02LogY ^ 2) 5 0 q11EdgeS002G000082P02LogH6 q11EdgeS002G000082P02LogH5 q11EdgeS002G000082P02LogH6_exact hBridge32
theorem q11EdgeS002G000082P02LogH4_exact : hsum (q11EdgeS002G000082P02LogY ^ 2) 4 2 = q11EdgeS002G000082P02LogH4 := by
  have hBridge1 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt2 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge6 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge8 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P02LogH4 = N3.frac (12081006536679493475870996) (108504890372248208825595939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12056098930249800980621771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2767511825521388361025 : Int) * (1 : Int) * (12056098930249800980621771 : Int) = (2767511825521388361025 : Int) * 1096008993659072816420161 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH5) = N3.frac (2767511825521388361025) (12056098930249800980621771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12056098930249800980621771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108504890372248208825595939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12056098930249800980621771 + (2767511825521388361025 : Int) * 9) * (108504890372248208825595939 : Int) = (12081006536679493475870996 : Int) * 9 * 12056098930249800980621771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH5)) = N3.frac (12081006536679493475870996) (108504890372248208825595939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108504890372248208825595939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108504890372248208825595939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12081006536679493475870996 : Int) * 108504890372248208825595939 = (12081006536679493475870996 : Int) * 108504890372248208825595939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH5)) = q11EdgeS002G000082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P02LogY ^ 2) 4 1 q11EdgeS002G000082P02LogH5 q11EdgeS002G000082P02LogH4 q11EdgeS002G000082P02LogH5_exact hBridge32
theorem q11EdgeS002G000082P02LogH3_exact : hsum (q11EdgeS002G000082P02LogY ^ 2) 3 3 = q11EdgeS002G000082P02LogH3 := by
  have hBridge1 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt2 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge6 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge8 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P02LogH3 = N3.frac (119156376003157010028383780977390649876186859642479) (832456349927830447357954893495306225442858075283253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P02LogH4 = N3.frac (12081006536679493475870996) (108504890372248208825595939) := rfl
  have hInt19 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108504890372248208825595939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118922335703975778193993556213615175063265439326179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2767511825521388361025 : Int) * (12081006536679493475870996 : Int) * (118922335703975778193993556213615175063265439326179 : Int) = (33434328454461690627174966253639258988774330900 : Int) * 1096008993659072816420161 * 108504890372248208825595939 := rfl
  have hBridge23 : ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH4) = N3.frac (33434328454461690627174966253639258988774330900) (118922335703975778193993556213615175063265439326179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118922335703975778193993556213615175063265439326179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (832456349927830447357954893495306225442858075283253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118922335703975778193993556213615175063265439326179 + (33434328454461690627174966253639258988774330900 : Int) * 7) * (832456349927830447357954893495306225442858075283253 : Int) = (119156376003157010028383780977390649876186859642479 : Int) * 7 * 118922335703975778193993556213615175063265439326179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH4)) = N3.frac (119156376003157010028383780977390649876186859642479) (832456349927830447357954893495306225442858075283253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (832456349927830447357954893495306225442858075283253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (832456349927830447357954893495306225442858075283253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119156376003157010028383780977390649876186859642479 : Int) * 832456349927830447357954893495306225442858075283253 = (119156376003157010028383780977390649876186859642479 : Int) * 832456349927830447357954893495306225442858075283253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH4)) = q11EdgeS002G000082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P02LogY ^ 2) 3 2 q11EdgeS002G000082P02LogH4 q11EdgeS002G000082P02LogH3 q11EdgeS002G000082P02LogH4_exact hBridge32
theorem q11EdgeS002G000082P02LogH2_exact : hsum (q11EdgeS002G000082P02LogY ^ 2) 2 4 = q11EdgeS002G000082P02LogH2 := by
  have hBridge1 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt2 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge6 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge8 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P02LogH2 = N3.frac (914028479747881472428189757377874972570906481941404391001498288335924768608) (4561898231747532111886569777559935433117775504619764940238996220597674318665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P02LogH3 = N3.frac (119156376003157010028383780977390649876186859642479) (832456349927830447357954893495306225442858075283253) := rfl
  have hInt19 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (832456349927830447357954893495306225442858075283253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (912379646349506422377313955511987086623555100923952988047799244119534863733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2767511825521388361025 : Int) * (119156376003157010028383780977390649876186859642479 : Int) * (912379646349506422377313955511987086623555100923952988047799244119534863733 : Int) = (329766679675010010175160373177577189470276203490280590739808843277980975 : Int) * 1096008993659072816420161 * 832456349927830447357954893495306225442858075283253 := rfl
  have hBridge23 : ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH3) = N3.frac (329766679675010010175160373177577189470276203490280590739808843277980975) (912379646349506422377313955511987086623555100923952988047799244119534863733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (912379646349506422377313955511987086623555100923952988047799244119534863733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4561898231747532111886569777559935433117775504619764940238996220597674318665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 912379646349506422377313955511987086623555100923952988047799244119534863733 + (329766679675010010175160373177577189470276203490280590739808843277980975 : Int) * 5) * (4561898231747532111886569777559935433117775504619764940238996220597674318665 : Int) = (914028479747881472428189757377874972570906481941404391001498288335924768608 : Int) * 5 * 912379646349506422377313955511987086623555100923952988047799244119534863733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH3)) = N3.frac (914028479747881472428189757377874972570906481941404391001498288335924768608) (4561898231747532111886569777559935433117775504619764940238996220597674318665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4561898231747532111886569777559935433117775504619764940238996220597674318665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4561898231747532111886569777559935433117775504619764940238996220597674318665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (914028479747881472428189757377874972570906481941404391001498288335924768608 : Int) * 4561898231747532111886569777559935433117775504619764940238996220597674318665 = (914028479747881472428189757377874972570906481941404391001498288335924768608 : Int) * 4561898231747532111886569777559935433117775504619764940238996220597674318665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH3)) = q11EdgeS002G000082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P02LogY ^ 2) 2 3 q11EdgeS002G000082P02LogH3 q11EdgeS002G000082P02LogH2 q11EdgeS002G000082P02LogH3_exact hBridge32
theorem q11EdgeS002G000082P02LogH1_exact : hsum (q11EdgeS002G000082P02LogY ^ 2) 1 5 = q11EdgeS002G000082P02LogH1 := by
  have hBridge1 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt2 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge6 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge8 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P02LogH1 = N3.frac (333831349602160880827856601729167975295295380742047447010605282159305914652088972005263935501114311) (999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P02LogH2 = N3.frac (914028479747881472428189757377874972570906481941404391001498288335924768608) (4561898231747532111886569777559935433117775504619764940238996220597674318665) := rfl
  have hInt19 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4561898231747532111886569777559935433117775504619764940238996220597674318665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2767511825521388361025 : Int) * (914028479747881472428189757377874972570906481941404391001498288335924768608 : Int) * (999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013 : Int) = (505916925313119760925869388602489512913695394657619474084309540239588164061567895866445498140640 : Int) * 1096008993659072816420161 * 4561898231747532111886569777559935433117775504619764940238996220597674318665 := rfl
  have hBridge23 : ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH2) = N3.frac (505916925313119760925869388602489512913695394657619474084309540239588164061567895866445498140640) (999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013 + (505916925313119760925869388602489512913695394657619474084309540239588164061567895866445498140640 : Int) * 3) * (999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013 : Int) = (333831349602160880827856601729167975295295380742047447010605282159305914652088972005263935501114311 : Int) * 3 * 999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH2)) = N3.frac (333831349602160880827856601729167975295295380742047447010605282159305914652088972005263935501114311) (999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (333831349602160880827856601729167975295295380742047447010605282159305914652088972005263935501114311 : Int) * 999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013 = (333831349602160880827856601729167975295295380742047447010605282159305914652088972005263935501114311 : Int) * 999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH2)) = q11EdgeS002G000082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P02LogY ^ 2) 1 4 q11EdgeS002G000082P02LogH2 q11EdgeS002G000082P02LogH1 q11EdgeS002G000082P02LogH2_exact hBridge32
theorem q11EdgeS002G000082P02LogH0_exact : hsum (q11EdgeS002G000082P02LogY ^ 2) 0 6 = q11EdgeS002G000082P02LogH0 := by
  have hBridge1 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt2 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge6 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge8 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P02LogH0 = N3.frac (1096906898295134567223681873067992830821336586736194152365133595800774989743544152775320532615871867114843397428574331871868) (1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P02LogH1 = N3.frac (333831349602160880827856601729167975295295380742047447010605282159305914652088972005263935501114311) (999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013) := rfl
  have hInt19 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2767511825521388361025 : Int) * (333831349602160880827856601729167975295295380742047447010605282159305914652088972005263935501114311 : Int) * (1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093 : Int) = (923882207753745063471343382142994317780334904647625333271260485482985676450345174768703105951672827372694877673462128775 : Int) * 1096008993659072816420161 * 999976298030543283200792197021696457347145056042169482609562917857198979464082212328192470008921013 := rfl
  have hBridge23 : ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH1) = N3.frac (923882207753745063471343382142994317780334904647625333271260485482985676450345174768703105951672827372694877673462128775) (1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093 + (923882207753745063471343382142994317780334904647625333271260485482985676450345174768703105951672827372694877673462128775 : Int) * 1) * (1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093 : Int) = (1096906898295134567223681873067992830821336586736194152365133595800774989743544152775320532615871867114843397428574331871868 : Int) * 1 * 1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH1)) = N3.frac (1096906898295134567223681873067992830821336586736194152365133595800774989743544152775320532615871867114843397428574331871868) (1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1096906898295134567223681873067992830821336586736194152365133595800774989743544152775320532615871867114843397428574331871868 : Int) * 1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093 = (1096906898295134567223681873067992830821336586736194152365133595800774989743544152775320532615871867114843397428574331871868 : Int) * 1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P02LogY ^ 2) * q11EdgeS002G000082P02LogH1)) = q11EdgeS002G000082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P02LogY ^ 2) 0 5 q11EdgeS002G000082P02LogH1 q11EdgeS002G000082P02LogH0 q11EdgeS002G000082P02LogH1_exact hBridge32
theorem q11EdgeS002G000082P02LogP0_exact : (q11EdgeS002G000082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P02LogP0 := by
  have hBridge1 : q11EdgeS002G000082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082P02LogP1_exact : (q11EdgeS002G000082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P02LogP1 := by
  have hBridge1 : q11EdgeS002G000082P02LogP1 = N3.frac (2767511825521388361025) (1096008993659072816420161) := rfl
  have hBridge2 : q11EdgeS002G000082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt4 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge8 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge10 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2767511825521388361025 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1 * 1096008993659072816420161 := rfl
  have hBridge15 : (q11EdgeS002G000082P02LogP0 * (q11EdgeS002G000082P02LogY ^ 2)) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2767511825521388361025 : Int) * 1096008993659072816420161 = (2767511825521388361025 : Int) * 1096008993659072816420161 := rfl
  have hBridge19 : (q11EdgeS002G000082P02LogP0 * (q11EdgeS002G000082P02LogY ^ 2)) = q11EdgeS002G000082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P02LogY ^ 2) 0 q11EdgeS002G000082P02LogP0 q11EdgeS002G000082P02LogP1 q11EdgeS002G000082P02LogP0_exact hBridge19
theorem q11EdgeS002G000082P02LogP2_exact : (q11EdgeS002G000082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P02LogP2 := by
  have hBridge1 : q11EdgeS002G000082P02LogP2 = N3.frac (7659121704400727534379959064262335739050625) (1201235714181573517111046022359749243063287265921) := rfl
  have hBridge2 : q11EdgeS002G000082P02LogP1 = N3.frac (2767511825521388361025) (1096008993659072816420161) := rfl
  have hBridge3 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt4 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge8 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge10 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge9.trans hBridge8
  have hInt11 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1201235714181573517111046022359749243063287265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2767511825521388361025 : Int) * (2767511825521388361025 : Int) * (1201235714181573517111046022359749243063287265921 : Int) = (7659121704400727534379959064262335739050625 : Int) * 1096008993659072816420161 * 1096008993659072816420161 := rfl
  have hBridge15 : (q11EdgeS002G000082P02LogP1 * (q11EdgeS002G000082P02LogY ^ 2)) = N3.frac (7659121704400727534379959064262335739050625) (1201235714181573517111046022359749243063287265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1201235714181573517111046022359749243063287265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1201235714181573517111046022359749243063287265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7659121704400727534379959064262335739050625 : Int) * 1201235714181573517111046022359749243063287265921 = (7659121704400727534379959064262335739050625 : Int) * 1201235714181573517111046022359749243063287265921 := rfl
  have hBridge19 : (q11EdgeS002G000082P02LogP1 * (q11EdgeS002G000082P02LogY ^ 2)) = q11EdgeS002G000082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P02LogY ^ 2) 1 q11EdgeS002G000082P02LogP1 q11EdgeS002G000082P02LogP2 q11EdgeS002G000082P02LogP1_exact hBridge19
theorem q11EdgeS002G000082P02LogP3_exact : (q11EdgeS002G000082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P02LogP3 := by
  have hBridge1 : q11EdgeS002G000082P02LogP3 = N3.frac (21196709890036544902348130612329905256065050842762512458251890625) (1316565146247484014974479012282809648807438818072082233835208144472633281) := rfl
  have hBridge2 : q11EdgeS002G000082P02LogP2 = N3.frac (7659121704400727534379959064262335739050625) (1201235714181573517111046022359749243063287265921) := rfl
  have hBridge3 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt4 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge8 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge10 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge9.trans hBridge8
  have hInt11 : (1201235714181573517111046022359749243063287265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1316565146247484014974479012282809648807438818072082233835208144472633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7659121704400727534379959064262335739050625 : Int) * (2767511825521388361025 : Int) * (1316565146247484014974479012282809648807438818072082233835208144472633281 : Int) = (21196709890036544902348130612329905256065050842762512458251890625 : Int) * 1201235714181573517111046022359749243063287265921 * 1096008993659072816420161 := rfl
  have hBridge15 : (q11EdgeS002G000082P02LogP2 * (q11EdgeS002G000082P02LogY ^ 2)) = N3.frac (21196709890036544902348130612329905256065050842762512458251890625) (1316565146247484014974479012282809648807438818072082233835208144472633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1316565146247484014974479012282809648807438818072082233835208144472633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1316565146247484014974479012282809648807438818072082233835208144472633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21196709890036544902348130612329905256065050842762512458251890625 : Int) * 1316565146247484014974479012282809648807438818072082233835208144472633281 = (21196709890036544902348130612329905256065050842762512458251890625 : Int) * 1316565146247484014974479012282809648807438818072082233835208144472633281 := rfl
  have hBridge19 : (q11EdgeS002G000082P02LogP2 * (q11EdgeS002G000082P02LogY ^ 2)) = q11EdgeS002G000082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P02LogY ^ 2) 2 q11EdgeS002G000082P02LogP2 q11EdgeS002G000082P02LogP3 q11EdgeS002G000082P02LogP2_exact hBridge19
theorem q11EdgeS002G000082P02LogP4_exact : (q11EdgeS002G000082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P02LogP4 := by
  have hBridge1 : q11EdgeS002G000082P02LogP4 = N3.frac (58662145282822305528080483860256614091225000134624758694613167487213237614576312890625) (1442967241025314982973726114028422016373946689815540378945978236446174573541244173633755367978241) := rfl
  have hBridge2 : q11EdgeS002G000082P02LogP3 = N3.frac (21196709890036544902348130612329905256065050842762512458251890625) (1316565146247484014974479012282809648807438818072082233835208144472633281) := rfl
  have hBridge3 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt4 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge8 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge10 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge9.trans hBridge8
  have hInt11 : (1316565146247484014974479012282809648807438818072082233835208144472633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1442967241025314982973726114028422016373946689815540378945978236446174573541244173633755367978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21196709890036544902348130612329905256065050842762512458251890625 : Int) * (2767511825521388361025 : Int) * (1442967241025314982973726114028422016373946689815540378945978236446174573541244173633755367978241 : Int) = (58662145282822305528080483860256614091225000134624758694613167487213237614576312890625 : Int) * 1316565146247484014974479012282809648807438818072082233835208144472633281 * 1096008993659072816420161 := rfl
  have hBridge15 : (q11EdgeS002G000082P02LogP3 * (q11EdgeS002G000082P02LogY ^ 2)) = N3.frac (58662145282822305528080483860256614091225000134624758694613167487213237614576312890625) (1442967241025314982973726114028422016373946689815540378945978236446174573541244173633755367978241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1442967241025314982973726114028422016373946689815540378945978236446174573541244173633755367978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1442967241025314982973726114028422016373946689815540378945978236446174573541244173633755367978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58662145282822305528080483860256614091225000134624758694613167487213237614576312890625 : Int) * 1442967241025314982973726114028422016373946689815540378945978236446174573541244173633755367978241 = (58662145282822305528080483860256614091225000134624758694613167487213237614576312890625 : Int) * 1442967241025314982973726114028422016373946689815540378945978236446174573541244173633755367978241 := rfl
  have hBridge19 : (q11EdgeS002G000082P02LogP3 * (q11EdgeS002G000082P02LogY ^ 2)) = q11EdgeS002G000082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P02LogY ^ 2) 3 q11EdgeS002G000082P02LogP3 q11EdgeS002G000082P02LogP4 q11EdgeS002G000082P02LogP3_exact hBridge19
theorem q11EdgeS002G000082P02LogP5_exact : (q11EdgeS002G000082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P02LogP5 := by
  have hBridge1 : q11EdgeS002G000082P02LogP5 = N3.frac (162348180780664459705946765600579507626114977765140334279810912110738649287416665894252443568455548837890625) (1581505073719164245541429335766017080091711763104684743191720541580507942376758741126337416320231160587980811761761716801) := rfl
  have hBridge2 : q11EdgeS002G000082P02LogP4 = N3.frac (58662145282822305528080483860256614091225000134624758694613167487213237614576312890625) (1442967241025314982973726114028422016373946689815540378945978236446174573541244173633755367978241) := rfl
  have hBridge3 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt4 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge8 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge10 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge9.trans hBridge8
  have hInt11 : (1442967241025314982973726114028422016373946689815540378945978236446174573541244173633755367978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1581505073719164245541429335766017080091711763104684743191720541580507942376758741126337416320231160587980811761761716801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58662145282822305528080483860256614091225000134624758694613167487213237614576312890625 : Int) * (2767511825521388361025 : Int) * (1581505073719164245541429335766017080091711763104684743191720541580507942376758741126337416320231160587980811761761716801 : Int) = (162348180780664459705946765600579507626114977765140334279810912110738649287416665894252443568455548837890625 : Int) * 1442967241025314982973726114028422016373946689815540378945978236446174573541244173633755367978241 * 1096008993659072816420161 := rfl
  have hBridge15 : (q11EdgeS002G000082P02LogP4 * (q11EdgeS002G000082P02LogY ^ 2)) = N3.frac (162348180780664459705946765600579507626114977765140334279810912110738649287416665894252443568455548837890625) (1581505073719164245541429335766017080091711763104684743191720541580507942376758741126337416320231160587980811761761716801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1581505073719164245541429335766017080091711763104684743191720541580507942376758741126337416320231160587980811761761716801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1581505073719164245541429335766017080091711763104684743191720541580507942376758741126337416320231160587980811761761716801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162348180780664459705946765600579507626114977765140334279810912110738649287416665894252443568455548837890625 : Int) * 1581505073719164245541429335766017080091711763104684743191720541580507942376758741126337416320231160587980811761761716801 = (162348180780664459705946765600579507626114977765140334279810912110738649287416665894252443568455548837890625 : Int) * 1581505073719164245541429335766017080091711763104684743191720541580507942376758741126337416320231160587980811761761716801 := rfl
  have hBridge19 : (q11EdgeS002G000082P02LogP4 * (q11EdgeS002G000082P02LogY ^ 2)) = q11EdgeS002G000082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P02LogY ^ 2) 4 q11EdgeS002G000082P02LogP4 q11EdgeS002G000082P02LogP5 q11EdgeS002G000082P02LogP4_exact hBridge19
theorem q11EdgeS002G000082P02LogP6_exact : (q11EdgeS002G000082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P02LogP6 := by
  have hBridge1 : q11EdgeS002G000082P02LogP6 = N3.frac (449300510162373075486064744276657751770336879046019524649000394299776156599781794218506296697720225915485653743295261386962890625) (1733343784313658972676330631827994309131368242351547591326164419300498669961540329229448671483069862013976301360524389162612013056663146308824961) := rfl
  have hBridge2 : q11EdgeS002G000082P02LogP5 = N3.frac (162348180780664459705946765600579507626114977765140334279810912110738649287416665894252443568455548837890625) (1581505073719164245541429335766017080091711763104684743191720541580507942376758741126337416320231160587980811761761716801) := rfl
  have hBridge3 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hInt4 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge8 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge10 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge9.trans hBridge8
  have hInt11 : (1581505073719164245541429335766017080091711763104684743191720541580507942376758741126337416320231160587980811761761716801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1733343784313658972676330631827994309131368242351547591326164419300498669961540329229448671483069862013976301360524389162612013056663146308824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162348180780664459705946765600579507626114977765140334279810912110738649287416665894252443568455548837890625 : Int) * (2767511825521388361025 : Int) * (1733343784313658972676330631827994309131368242351547591326164419300498669961540329229448671483069862013976301360524389162612013056663146308824961 : Int) = (449300510162373075486064744276657751770336879046019524649000394299776156599781794218506296697720225915485653743295261386962890625 : Int) * 1581505073719164245541429335766017080091711763104684743191720541580507942376758741126337416320231160587980811761761716801 * 1096008993659072816420161 := rfl
  have hBridge15 : (q11EdgeS002G000082P02LogP5 * (q11EdgeS002G000082P02LogY ^ 2)) = N3.frac (449300510162373075486064744276657751770336879046019524649000394299776156599781794218506296697720225915485653743295261386962890625) (1733343784313658972676330631827994309131368242351547591326164419300498669961540329229448671483069862013976301360524389162612013056663146308824961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1733343784313658972676330631827994309131368242351547591326164419300498669961540329229448671483069862013976301360524389162612013056663146308824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1733343784313658972676330631827994309131368242351547591326164419300498669961540329229448671483069862013976301360524389162612013056663146308824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (449300510162373075486064744276657751770336879046019524649000394299776156599781794218506296697720225915485653743295261386962890625 : Int) * 1733343784313658972676330631827994309131368242351547591326164419300498669961540329229448671483069862013976301360524389162612013056663146308824961 = (449300510162373075486064744276657751770336879046019524649000394299776156599781794218506296697720225915485653743295261386962890625 : Int) * 1733343784313658972676330631827994309131368242351547591326164419300498669961540329229448671483069862013976301360524389162612013056663146308824961 := rfl
  have hBridge19 : (q11EdgeS002G000082P02LogP5 * (q11EdgeS002G000082P02LogY ^ 2)) = q11EdgeS002G000082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P02LogY ^ 2) 5 q11EdgeS002G000082P02LogP5 q11EdgeS002G000082P02LogP6 q11EdgeS002G000082P02LogP5_exact hBridge19
def q11EdgeS002G000082P02LogPositive : QI := ⟨((1413652289953 : Rat) / 1099511627776), ((1413652289955 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P02LogPositive_exact : logPos q11EdgeS002G000082P02LogArgument q11EdgeS002G000082P02LogK = q11EdgeS002G000082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082P02LogArgument q11EdgeS002G000082P02LogK q11EdgeS002G000082P02LogDown q11EdgeS002G000082P02LogUp q11EdgeS002G000082P02LogY q11EdgeS002G000082P02LogH0 q11EdgeS002G000082P02LogP6 q11EdgeS002G000082P02LogPositive
    q11EdgeS002G000082P02LogDown_exact q11EdgeS002G000082P02LogUp_exact q11EdgeS002G000082P02LogY_exact q11EdgeS002G000082P02LogH0_exact q11EdgeS002G000082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P02LogDown = N3.frac (497148667743) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G000082P02LogUp = N3.frac (994297335487) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082P02LogY = N3.frac (-52607146145) (1046904481631) := rfl
  have hBridge7 : q11EdgeS002G000082P02LogH0 = N3.frac (1096906898295134567223681873067992830821336586736194152365133595800774989743544152775320532615871867114843397428574331871868) (1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093) := rfl
  have hBridge8 : q11EdgeS002G000082P02LogP6 = N3.frac (449300510162373075486064744276657751770336879046019524649000394299776156599781794218506296697720225915485653743295261386962890625) (1733343784313658972676330631827994309131368242351547591326164419300498669961540329229448671483069862013976301360524389162612013056663146308824961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (497148667743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497148667742 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1046904481631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046904481630 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52607146145 : Int) * 1 < (0 : Int) * 1046904481631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52607146144 rfl
  have hBridge16 : q11EdgeS002G000082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G000082P02LogY) = N3.frac (52607146145) (1046904481631) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52607146145) (1046904481631))
  have hInt18 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52607146145 : Int) * (1096906898295134567223681873067992830821336586736194152365133595800774989743544152775320532615871867114843397428574331871868 : Int) * (1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683 : Int) = (-57705141506070795520377559201475238372830314202666434334566980476740728189699503315311494608542410459904586107313327075779091290148860 : Int) * 1046904481631 * 1095983016087380822160210529685849836503556251831546527031862335315292004067093807600551829509920194287470702550900869743093 := rfl
  have hBridge22 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogH0) = N3.frac (-57705141506070795520377559201475238372830314202666434334566980476740728189699503315311494608542410459904586107313327075779091290148860) (1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-57705141506070795520377559201475238372830314202666434334566980476740728189699503315311494608542410459904586107313327075779091290148860 : Int) * (1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683 : Int) = (-115410283012141591040755118402950476745660628405332868669133960953481456379399006630622989217084820919809172214626654151558182580297720 : Int) * 1 * 1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogH0)) = N3.frac (-115410283012141591040755118402950476745660628405332868669133960953481456379399006630622989217084820919809172214626654151558182580297720) (1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1733343784313658972676330631827994309131368242351547591326164419300498669961540329229448671483069862013976301360524389162612013056663146308824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1814645376005207015902625912857053092155593039640822511567944793235264691695891329078257039078904865884300557452958425682617243695059335017021906836418791391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52607146145 : Int) * (449300510162373075486064744276657751770336879046019524649000394299776156599781794218506296697720225915485653743295261386962890625 : Int) * (1814645376005207015902625912857053092155593039640822511567944793235264691695891329078257039078904865884300557452958425682617243695059335017021906836418791391 : Int) = (23636417601135018062108524913094186659529244671857137313733393571090949211031127123563276813979698813058370205124400129669932184801025390625 : Int) * 1046904481631 * 1733343784313658972676330631827994309131368242351547591326164419300498669961540329229448671483069862013976301360524389162612013056663146308824961 := rfl
  have hBridge32 : ((-q11EdgeS002G000082P02LogY) * q11EdgeS002G000082P02LogP6) = N3.frac (23636417601135018062108524913094186659529244671857137313733393571090949211031127123563276813979698813058370205124400129669932184801025390625) (1814645376005207015902625912857053092155593039640822511567944793235264691695891329078257039078904865884300557452958425682617243695059335017021906836418791391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1046904481631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52607146145 : Int) * (-52607146145 : Int) * (1096008993659072816420161 : Int) = (2767511825521388361025 : Int) * 1046904481631 * 1046904481631 := rfl
  have hBridge37 : (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) = N3.frac (2767511825521388361025) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G000082P02LogY ^ 2) = (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogY) := pow_two q11EdgeS002G000082P02LogY
  have hBridge39 : (q11EdgeS002G000082P02LogY ^ 2) = N3.frac (2767511825521388361025) (1096008993659072816420161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1096008993659072816420161 - (2767511825521388361025 : Int) * 1) * (1096008993659072816420161 : Int) = (1093241481833551428059136 : Int) * 1 * 1096008993659072816420161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G000082P02LogY ^ 2)) = N3.frac (1093241481833551428059136) (1096008993659072816420161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1814645376005207015902625912857053092155593039640822511567944793235264691695891329078257039078904865884300557452958425682617243695059335017021906836418791391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1096008993659072816420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1810063248881910536502137810279364153812065357627851513791542939954905435835196046996687068938400074104968021032267315503710773468544543273365081195718639616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1093241481833551428059136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (23636417601135018062108524913094186659529244671857137313733393571090949211031127123563276813979698813058370205124400129669932184801025390625 : Int) * 1096008993659072816420161 * (1810063248881910536502137810279364153812065357627851513791542939954905435835196046996687068938400074104968021032267315503710773468544543273365081195718639616 : Int) = (23636417601135018062108524913094186659529244671857137313733393571090949211031127123563276813979698813058370205124400129669932184801025390625 : Int) * 1814645376005207015902625912857053092155593039640822511567944793235264691695891329078257039078904865884300557452958425682617243695059335017021906836418791391 * (1093241481833551428059136 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G000082P02LogY) * q11EdgeS002G000082P02LogP6) / ((1 : Rat) - (q11EdgeS002G000082P02LogY ^ 2))) = N3.frac (23636417601135018062108524913094186659529244671857137313733393571090949211031127123563276813979698813058370205124400129669932184801025390625) (1810063248881910536502137810279364153812065357627851513791542939954905435835196046996687068938400074104968021032267315503710773468544543273365081195718639616) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1810063248881910536502137810279364153812065357627851513791542939954905435835196046996687068938400074104968021032267315503710773468544543273365081195718639616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (905031624440955268251068905139682076906032678813925756895771469977452717917598023498343534469200037052484010516133657751855386734272271636682540597859319808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (23636417601135018062108524913094186659529244671857137313733393571090949211031127123563276813979698813058370205124400129669932184801025390625 : Int) * (905031624440955268251068905139682076906032678813925756895771469977452717917598023498343534469200037052484010516133657751855386734272271636682540597859319808 : Int) = (23636417601135018062108524913094186659529244671857137313733393571090949211031127123563276813979698813058370205124400129669932184801025390625 : Int) * 1 * 1810063248881910536502137810279364153812065357627851513791542939954905435835196046996687068938400074104968021032267315503710773468544543273365081195718639616 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G000082P02LogY) * q11EdgeS002G000082P02LogP6) / ((1 : Rat) - (q11EdgeS002G000082P02LogY ^ 2)))) = N3.frac (23636417601135018062108524913094186659529244671857137313733393571090949211031127123563276813979698813058370205124400129669932184801025390625) (905031624440955268251068905139682076906032678813925756895771469977452717917598023498343534469200037052484010516133657751855386734272271636682540597859319808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G000082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G000082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G000082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G000082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((994297335487 : Int) * 549755813888 - (497148667743 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G000082P02LogUp - q11EdgeS002G000082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (994297335486 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (497148667743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (994297335486 : Int) = (1 : Int) * 1099511627776 * (497148667743 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G000082P02LogUp - q11EdgeS002G000082P02LogDown) / q11EdgeS002G000082P02LogDown) = N3.frac (1) (994297335486) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (905031624440955268251068905139682076906032678813925756895771469977452717917598023498343534469200037052484010516133657751855386734272271636682540597859319808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-115410283012141591040755118402950476745660628405332868669133960953481456379399006630622989217084820919809172214626654151558182580297720 : Int) * 905031624440955268251068905139682076906032678813925756895771469977452717917598023498343534469200037052484010516133657751855386734272271636682540597859319808 - (23636417601135018062108524913094186659529244671857137313733393571090949211031127123563276813979698813058370205124400129669932184801025390625 : Int) * 1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683) * (29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664 : Int) = (-3004078781405315546396331410017295436199337125149585065543561620715318893105313640056179388968200815031709557388994883393789893979744616453518142629377080385 : Int) * 1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683 * 905031624440955268251068905139682076906032678813925756895771469977452717917598023498343534469200037052484010516133657751855386734272271636682540597859319808 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P02LogY) * q11EdgeS002G000082P02LogP6) / ((1 : Rat) - (q11EdgeS002G000082P02LogY ^ 2))))) = N3.frac (-3004078781405315546396331410017295436199337125149585065543561620715318893105313640056179388968200815031709557388994883393789893979744616453518142629377080385) (29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G000082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14241239360118638921873700079731706875752963257245802868633488897922487111702315700266521757833290683141695188060956337838758355250828248982679290642432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3004078781405315546396331410017295436199337125149585065543561620715318893105313640056179388968200815031709557388994883393789893979744616453518142629377080385 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664) * (14241239360118638921873700079731706875752963257245802868633488897922487111702315700266521757833290683141695188060956337838758355250828248982679290642432000000000000000000000 : Int) = (18310093431147491014526573243198017411806184698866955601245647960457387347696650301722584849153700936995358654418080518298833945399414746775270843900713912985716152615561163 : Int) * 29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P02LogY) * q11EdgeS002G000082P02LogP6) / ((1 : Rat) - (q11EdgeS002G000082P02LogY ^ 2))))) + ((q11EdgeS002G000082P02LogK : Rat) * L2.lo)) = N3.frac (18310093431147491014526573243198017411806184698866955601245647960457387347696650301722584849153700936995358654418080518298833945399414746775270843900713912985716152615561163) (14241239360118638921873700079731706875752963257245802868633488897922487111702315700266521757833290683141695188060956337838758355250828248982679290642432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (905031624440955268251068905139682076906032678813925756895771469977452717917598023498343534469200037052484010516133657751855386734272271636682540597859319808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-115410283012141591040755118402950476745660628405332868669133960953481456379399006630622989217084820919809172214626654151558182580297720 : Int) * 905031624440955268251068905139682076906032678813925756895771469977452717917598023498343534469200037052484010516133657751855386734272271636682540597859319808 + (23636417601135018062108524913094186659529244671857137313733393571090949211031127123563276813979698813058370205124400129669932184801025390625 : Int) * 1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683) * (29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664 : Int) = (-3004078781405313986392769735106103337036692860933265536613413278144256186701337948053531460913810659855439834728873221541356355769336058237993945761701299135 : Int) * 1147389531333339353424125802214592560360461659311754511215350167173808880465259986390705760982631689772703323252150264430459829307624683 * 905031624440955268251068905139682076906032678813925756895771469977452717917598023498343534469200037052484010516133657751855386734272271636682540597859319808 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P02LogY) * q11EdgeS002G000082P02LogP6) / ((1 : Rat) - (q11EdgeS002G000082P02LogY ^ 2))))) = N3.frac (-3004078781405313986392769735106103337036692860933265536613413278144256186701337948053531460913810659855439834728873221541356355769336058237993945761701299135) (29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (994297335486 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3004078781405313986392769735106103337036692860933265536613413278144256186701337948053531460913810659855439834728873221541356355769336058237993945761701299135 : Int) * 994297335486 + (1 : Int) * 29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664) * (29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664 : Int) = (-3004078781375276649933496837293218577034245992083204804891015536466234736454025845108905693869632457513166640479200210055620726070857874417084290374715442111 : Int) * 29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664 * 994297335486 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P02LogY) * q11EdgeS002G000082P02LogP6) / ((1 : Rat) - (q11EdgeS002G000082P02LogY ^ 2))))) + ((q11EdgeS002G000082P02LogUp - q11EdgeS002G000082P02LogDown) / q11EdgeS002G000082P02LogDown)) = N3.frac (-3004078781375276649933496837293218577034245992083204804891015536466234736454025845108905693869632457513166640479200210055620726070857874417084290374715442111) (29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G000082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14241239360118638921873700079731706875752963257245802868633488897922487111702315700266521757833290683141695188060956337838758355250828248982679290642432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3004078781375276649933496837293218577034245992083204804891015536466234736454025845108905693869632457513166640479200210055620726070857874417084290374715442111 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664) * (14241239360118638921873700079731706875752963257245802868633488897922487111702315700266521757833290683141695188060956337838758355250828248982679290642432000000000000000000000 : Int) = (18310093431161814676579951663044161089932358519746700740238121677694289230157439368020967405344730403180658332354997764060530337746250628698973230651470943569107841763252277 : Int) * 29866043606551523852285273869609508537899078400859549977560458509255939691280734775445336637483601222731972347032410705811227762230984964010523839729357553664 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P02LogY) * q11EdgeS002G000082P02LogP6) / ((1 : Rat) - (q11EdgeS002G000082P02LogY ^ 2))))) + ((q11EdgeS002G000082P02LogUp - q11EdgeS002G000082P02LogDown) / q11EdgeS002G000082P02LogDown)) + ((q11EdgeS002G000082P02LogK : Rat) * L2.hi)) = N3.frac (18310093431161814676579951663044161089932358519746700740238121677694289230157439368020967405344730403180658332354997764060530337746250628698973230651470943569107841763252277) (14241239360118638921873700079731706875752963257245802868633488897922487111702315700266521757833290683141695188060956337838758355250828248982679290642432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14241239360118638921873700079731706875752963257245802868633488897922487111702315700266521757833290683141695188060956337838758355250828248982679290642432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1413652289953 : Int) * 14241239360118638921873700079731706875752963257245802868633488897922487111702315700266521757833290683141695188060956337838758355250828248982679290642432000000000000000000000 ≤ (18310093431147491014526573243198017411806184698866955601245647960457387347696650301722584849153700936995358654418080518298833945399414746775270843900713912985716152615561163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11112491256135029478093537581476898744311690941375145826430274398983763774927548891930843409706077699460851983275213930289578830351070590483514486329495199431694277817663488 rfl
  have hInt115 : (18310093431147491014526573243198017411806184698866955601245647960457387347696650301722584849153700936995358654418080518298833945399414746775270843900713912985716152615561163 : Int) * 1099511627776 < ((1413652289953 : Int)+1) * 14241239360118638921873700079731706875752963257245802868633488897922487111702315700266521757833290683141695188060956337838758355250828248982679290642432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3128748103983609443780162498254808131441272315870657042203214498938723336774766808335678348127212983680843204785742407549179524899757658499164804312936800568305722182336511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P02LogY) * q11EdgeS002G000082P02LogP6) / ((1 : Rat) - (q11EdgeS002G000082P02LogY ^ 2))))) + ((q11EdgeS002G000082P02LogK : Rat) * L2.lo))) = N3.frac (1413652289953) 1099511627776 := root129_rdn_cert (1413652289953 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14241239360118638921873700079731706875752963257245802868633488897922487111702315700266521757833290683141695188060956337838758355250828248982679290642432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1413652289955 : Int)-1) * 14241239360118638921873700079731706875752963257245802868633488897922487111702315700266521757833290683141695188060956337838758355250828248982679290642432000000000000000000000 < (18310093431161814676579951663044161089932358519746700740238121677694289230157439368020967405344730403180658332354997764060530337746250628698973230651470943569107841763252277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12620284876039819561364016514626375174764761805767488409840323300722087442343020465226916426451985147107591126063694932827089772154787834401993492708274245199745104008445951 rfl
  have hInt119 : (18310093431161814676579951663044161089932358519746700740238121677694289230157439368020967405344730403180658332354997764060530337746250628698973230651470943569107841763252277 : Int) * 1099511627776 ≤ (1413652289955 : Int) * 14241239360118638921873700079731706875752963257245802868633488897922487111702315700266521757833290683141695188060956337838758355250828248982679290642432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1620954484078819360509683565105331700988201451478314458793165597200399669359295235039605331381305536034104061997261405011668583096040414580685797934157754800254895991554048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P02LogY) * q11EdgeS002G000082P02LogP6) / ((1 : Rat) - (q11EdgeS002G000082P02LogY ^ 2))))) + ((q11EdgeS002G000082P02LogUp - q11EdgeS002G000082P02LogDown) / q11EdgeS002G000082P02LogDown)) + ((q11EdgeS002G000082P02LogK : Rat) * L2.hi))) = N3.frac (1413652289955) 1099511627776 := root129_rup_cert (1413652289955 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G000082P02LogPositive.lo = N3.frac (1413652289953) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G000082P02LogPositive.hi = N3.frac (1413652289955) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1413652289953 : Int) * 1099511627776 = (1413652289953 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P02LogY) * q11EdgeS002G000082P02LogP6) / ((1 : Rat) - (q11EdgeS002G000082P02LogY ^ 2))))) + ((q11EdgeS002G000082P02LogK : Rat) * L2.lo))) = q11EdgeS002G000082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1413652289955 : Int) * 1099511627776 = (1413652289955 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G000082P02LogY * q11EdgeS002G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P02LogY) * q11EdgeS002G000082P02LogP6) / ((1 : Rat) - (q11EdgeS002G000082P02LogY ^ 2))))) + ((q11EdgeS002G000082P02LogUp - q11EdgeS002G000082P02LogDown) / q11EdgeS002G000082P02LogDown)) + ((q11EdgeS002G000082P02LogK : Rat) * L2.hi))) = q11EdgeS002G000082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G000082P02LogValue : QI := ⟨((1413652289953 : Rat) / 1099511627776), ((1413652289955 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P02LogValue_exact : logI q11EdgeS002G000082P02LogArgument = q11EdgeS002G000082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082P02LogArgument q11EdgeS002G000082P02LogK q11EdgeS002G000082P02LogPositive q11EdgeS002G000082P02LogValue q11EdgeS002G000082P02LogK_exact q11EdgeS002G000082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P02LogArgument = N3.frac (22246915785963836209285355087232965190761) (6150258508145454250710873329544025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt7 : (0 : Int) * 6150258508145454250710873329544025000000 < (22246915785963836209285355087232965190761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22246915785963836209285355087232965190760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P02LogPositive.lo = N3.frac (1413652289953) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G000082P02LogPositive.hi = N3.frac (1413652289955) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G000082P02LogValue.lo = N3.frac (1413652289953) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G000082P02LogValue.hi = N3.frac (1413652289955) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1413652289953 : Int) * 1099511627776 = (1413652289953 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G000082P02LogPositive.lo = q11EdgeS002G000082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1413652289955 : Int) * 1099511627776 = (1413652289955 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G000082P02LogPositive.hi = q11EdgeS002G000082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082P02AtanMagnitude : Rat := ((148743360763039459181 : Rat) / 11060217668750000000)
def q11EdgeS002G000082P02AtanReduced : Rat := ((11060217668750000000 : Rat) / 148743360763039459181)
def q11EdgeS002G000082P02AtanRatio : Rat := ((11060217668750000000 : Rat) / 148743360763039459181)
def q11EdgeS002G000082P02AtanDown : Rat := ((40878590715 : Rat) / 549755813888)
def q11EdgeS002G000082P02AtanUp : Rat := ((81757181431 : Rat) / 1099511627776)
def q11EdgeS002G000082P02AtanIndex : Nat := 0
theorem q11EdgeS002G000082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082P02AtanArgument = q11EdgeS002G000082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082P02AtanArgument = N3.frac (148743360763039459181) (11060217668750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (0 : Int) * 11060217668750000000 ≤ (148743360763039459181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148743360763039459181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082P02AtanMagnitude = N3.frac (148743360763039459181) (11060217668750000000) := rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148743360763039459181 : Int) * 11060217668750000000 = (148743360763039459181 : Int) * 11060217668750000000 := rfl
  have hBridge11 : q11EdgeS002G000082P02AtanArgument = q11EdgeS002G000082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082P02AtanMagnitude = q11EdgeS002G000082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G000082P02AtanMagnitude = N3.frac (148743360763039459181) (11060217668750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (1 : Int) * 11060217668750000000 < (148743360763039459181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137683143094289459180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148743360763039459181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148743360763039459181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11060217668750000000 * (148743360763039459181 : Int) = (11060217668750000000 : Int) * 1 * (148743360763039459181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082P02AtanMagnitude) = N3.frac (11060217668750000000) (148743360763039459181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082P02AtanReduced = N3.frac (11060217668750000000) (148743360763039459181) := rfl
  have hInt14 : (148743360763039459181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (148743360763039459181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11060217668750000000 : Int) * 148743360763039459181 = (11060217668750000000 : Int) * 148743360763039459181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082P02AtanMagnitude) = q11EdgeS002G000082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082P02AtanIndex_exact : atIdx q11EdgeS002G000082P02AtanReduced = q11EdgeS002G000082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G000082P02AtanReduced = N3.frac (11060217668750000000) (148743360763039459181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (148743360763039459181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148743360763039459180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11060217668750000000 : Int) * 8 < (1 : Int) * 148743360763039459181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60261619413039459180 rfl
  have hBridge13 : q11EdgeS002G000082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082P02AtanIndex]
theorem q11EdgeS002G000082P02AtanRatio_exact : (q11EdgeS002G000082P02AtanReduced - (q11EdgeS002G000082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082P02AtanReduced * ((q11EdgeS002G000082P02AtanIndex : Rat) / 4)) = q11EdgeS002G000082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G000082P02AtanReduced = N3.frac (11060217668750000000) (148743360763039459181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (148743360763039459181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148743360763039459181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11060217668750000000 : Int) * 1 - (0 : Int) * 148743360763039459181) * (148743360763039459181 : Int) = (11060217668750000000 : Int) * 148743360763039459181 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082P02AtanReduced - ((q11EdgeS002G000082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (11060217668750000000) (148743360763039459181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (148743360763039459181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11060217668750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 148743360763039459181 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082P02AtanReduced * ((q11EdgeS002G000082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082P02AtanReduced * ((q11EdgeS002G000082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (148743360763039459181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148743360763039459181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11060217668750000000 : Int) * 1 * (148743360763039459181 : Int) = (11060217668750000000 : Int) * 148743360763039459181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P02AtanReduced - ((q11EdgeS002G000082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P02AtanReduced * ((q11EdgeS002G000082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11060217668750000000) (148743360763039459181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082P02AtanRatio = N3.frac (11060217668750000000) (148743360763039459181) := rfl
  have hInt35 : (148743360763039459181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (148743360763039459181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11060217668750000000 : Int) * 148743360763039459181 = (11060217668750000000 : Int) * 148743360763039459181 := rfl
  have hBridge38 : ((q11EdgeS002G000082P02AtanReduced - ((q11EdgeS002G000082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P02AtanReduced * ((q11EdgeS002G000082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082P02AtanDown_exact : rdn q11EdgeS002G000082P02AtanRatio = q11EdgeS002G000082P02AtanDown := by
  have hBridge1 : q11EdgeS002G000082P02AtanRatio = N3.frac (11060217668750000000) (148743360763039459181) := rfl
  have hInt2 : 0 < (148743360763039459181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (81757181430 : Int) * 148743360763039459181 ≤ (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112428164689903791170 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 < ((81757181430 : Int)+1) * 148743360763039459181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36315196073135668010 rfl
  have hBridge5 : (rdn q11EdgeS002G000082P02AtanRatio) = N3.frac (81757181430) 1099511627776 := root129_rdn_cert (81757181430 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81757181430 : Int) * 549755813888 = (40878590715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082P02AtanRatio) = q11EdgeS002G000082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082P02AtanUp_exact : rup q11EdgeS002G000082P02AtanRatio = q11EdgeS002G000082P02AtanUp := by
  have hBridge1 : q11EdgeS002G000082P02AtanRatio = N3.frac (11060217668750000000) (148743360763039459181) := rfl
  have hInt2 : 0 < (148743360763039459181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((81757181431 : Int)-1) * 148743360763039459181 < (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112428164689903791169 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 ≤ (81757181431 : Int) * 148743360763039459181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36315196073135668011 rfl
  have hBridge5 : (rup q11EdgeS002G000082P02AtanRatio) = N3.frac (81757181431) 1099511627776 := root129_rup_cert (81757181431 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P02AtanUp = N3.frac (81757181431) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81757181431 : Int) * 1099511627776 = (81757181431 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082P02AtanRatio) = q11EdgeS002G000082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082P02AtanH0 : Rat := ((193816403470578913504278823145960446276569990232747350901440919940294692690283202646990385282252376538883747215343367473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS002G000082P02AtanH1 : Rat := ((640341891721133016722172617965728911090551954560778524821141177819599700142876460151881538098037 : Rat) / (231 * 2 ^ 312))
def q11EdgeS002G000082P02AtanH2 : Rat := ((2117378560286553917398145186191646663803663089631125788477570142803748293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G000082P02AtanH3 : Rat := ((1000480968091158436022687373788692561309749128471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G000082P02AtanH4 : Rat := ((3309506471330629872540959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G000082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P02AtanP1 : Rat := ((1671059178844484211225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G000082P02AtanP2 : Rat := ((2792438779200401868400407329108310416000625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G000082P02AtanP3 : Rat := ((4666330453344117503326002154284042912521582964234989422232015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G000082P02AtanP4 : Rat := ((7797714335582230738450865159254097171208253069058165488094109383375478444020000390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G000082P02AtanP5 : Rat := ((13030442114481905289244070802698618854482918899373620627956281548684184965209492910122711754251145009765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G000082P02AtanP6 : Rat := ((21774639899806717179479322134653788813032523815752868023409644827252810716987519197163429270277064439324561519281268750244140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G000082P02AtanH6_exact : hsum (-q11EdgeS002G000082P02AtanDown ^ 2) 6 0 = q11EdgeS002G000082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40878590715 : Int) * (40878590715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02AtanDown ^ 2) = (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) := pow_two q11EdgeS002G000082P02AtanDown
  have hBridge8 : (q11EdgeS002G000082P02AtanDown ^ 2) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P02AtanDown ^ 2)) = N3.frac (-1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082P02AtanH5_exact : hsum (-q11EdgeS002G000082P02AtanDown ^ 2) 5 1 = q11EdgeS002G000082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40878590715 : Int) * (40878590715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02AtanDown ^ 2) = (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) := pow_two q11EdgeS002G000082P02AtanDown
  have hBridge8 : (q11EdgeS002G000082P02AtanDown ^ 2) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P02AtanDown ^ 2)) = N3.frac (-1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1671059178844484211225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH6)) = q11EdgeS002G000082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P02AtanDown ^ 2) 5 0 q11EdgeS002G000082P02AtanH6 q11EdgeS002G000082P02AtanH5 q11EdgeS002G000082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_efdd7c323df5d72e : q11EdgeS002G000082P02AtanH4 = N3.frac (3309506471330629872540959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanH4_exact : hsum (-q11EdgeS002G000082P02AtanDown ^ 2) 4 2 = q11EdgeS002G000082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40878590715 : Int) * (40878590715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02AtanDown ^ 2) = (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) := pow_two q11EdgeS002G000082P02AtanDown
  have hBridge8 : (q11EdgeS002G000082P02AtanDown ^ 2) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P02AtanDown ^ 2)) = N3.frac (-1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P02AtanH4 = N3.frac (3309506471330629872540959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_efdd7c323df5d72e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1671059178844484211225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1671059178844484211225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH5) = N3.frac (-1671059178844484211225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1671059178844484211225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3309506471330629872540959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH5)) = N3.frac (3309506471330629872540959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3309506471330629872540959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3309506471330629872540959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH5)) = q11EdgeS002G000082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P02AtanDown ^ 2) 4 1 q11EdgeS002G000082P02AtanH5 q11EdgeS002G000082P02AtanH4 q11EdgeS002G000082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3b83537cf2e2b477 : q11EdgeS002G000082P02AtanH3 = N3.frac (1000480968091158436022687373788692561309749128471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanH3_exact : hsum (-q11EdgeS002G000082P02AtanDown ^ 2) 3 3 = q11EdgeS002G000082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40878590715 : Int) * (40878590715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02AtanDown ^ 2) = (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) := pow_two q11EdgeS002G000082P02AtanDown
  have hBridge8 : (q11EdgeS002G000082P02AtanDown ^ 2) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P02AtanDown ^ 2)) = N3.frac (-1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P02AtanH3 = N3.frac (1000480968091158436022687373788692561309749128471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3b83537cf2e2b477
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P02AtanH4 = N3.frac (3309506471330629872540959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_efdd7c323df5d72e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1671059178844484211225 : Int) * (3309506471330629872540959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-614486796262474320335135529107430671957784975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH4) = N3.frac (-614486796262474320335135529107430671957784975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-614486796262474320335135529107430671957784975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000480968091158436022687373788692561309749128471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH4)) = N3.frac (1000480968091158436022687373788692561309749128471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000480968091158436022687373788692561309749128471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000480968091158436022687373788692561309749128471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH4)) = q11EdgeS002G000082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P02AtanDown ^ 2) 3 2 q11EdgeS002G000082P02AtanH4 q11EdgeS002G000082P02AtanH3 q11EdgeS002G000082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_72f32813910c0799 : q11EdgeS002G000082P02AtanH2 = N3.frac (2117378560286553917398145186191646663803663089631125788477570142803748293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanH2_exact : hsum (-q11EdgeS002G000082P02AtanDown ^ 2) 2 4 = q11EdgeS002G000082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40878590715 : Int) * (40878590715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02AtanDown ^ 2) = (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) := pow_two q11EdgeS002G000082P02AtanDown
  have hBridge8 : (q11EdgeS002G000082P02AtanDown ^ 2) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P02AtanDown ^ 2)) = N3.frac (-1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P02AtanH2 = N3.frac (2117378560286553917398145186191646663803663089631125788477570142803748293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_72f32813910c0799
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P02AtanH3 = N3.frac (1000480968091158436022687373788692561309749128471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3b83537cf2e2b477
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1671059178844484211225 : Int) * (1000480968091158436022687373788692561309749128471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1671862904987945826351923877935435110255694759470654102497463625286975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH3) = N3.frac (-1671862904987945826351923877935435110255694759470654102497463625286975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1671862904987945826351923877935435110255694759470654102497463625286975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2117378560286553917398145186191646663803663089631125788477570142803748293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH3)) = N3.frac (2117378560286553917398145186191646663803663089631125788477570142803748293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2117378560286553917398145186191646663803663089631125788477570142803748293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2117378560286553917398145186191646663803663089631125788477570142803748293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH3)) = q11EdgeS002G000082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P02AtanDown ^ 2) 2 3 q11EdgeS002G000082P02AtanH3 q11EdgeS002G000082P02AtanH2 q11EdgeS002G000082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d54357f6245e5a8d : q11EdgeS002G000082P02AtanH1 = N3.frac (640341891721133016722172617965728911090551954560778524821141177819599700142876460151881538098037) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanH1_exact : hsum (-q11EdgeS002G000082P02AtanDown ^ 2) 1 5 = q11EdgeS002G000082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40878590715 : Int) * (40878590715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02AtanDown ^ 2) = (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) := pow_two q11EdgeS002G000082P02AtanDown
  have hBridge8 : (q11EdgeS002G000082P02AtanDown ^ 2) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P02AtanDown ^ 2)) = N3.frac (-1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P02AtanH1 = N3.frac (640341891721133016722172617965728911090551954560778524821141177819599700142876460151881538098037) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d54357f6245e5a8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P02AtanH2 = N3.frac (2117378560286553917398145186191646663803663089631125788477570142803748293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_72f32813910c0799
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1671059178844484211225 : Int) * (2117378560286553917398145186191646663803663089631125788477570142803748293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-707652975651072999401668197693895293264255018102813713164143594392442250693943428237509037785 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH2) = N3.frac (-707652975651072999401668197693895293264255018102813713164143594392442250693943428237509037785) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-707652975651072999401668197693895293264255018102813713164143594392442250693943428237509037785 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (640341891721133016722172617965728911090551954560778524821141177819599700142876460151881538098037 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH2)) = N3.frac (640341891721133016722172617965728911090551954560778524821141177819599700142876460151881538098037) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (640341891721133016722172617965728911090551954560778524821141177819599700142876460151881538098037 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (640341891721133016722172617965728911090551954560778524821141177819599700142876460151881538098037 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH2)) = q11EdgeS002G000082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P02AtanDown ^ 2) 1 4 q11EdgeS002G000082P02AtanH2 q11EdgeS002G000082P02AtanH1 q11EdgeS002G000082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cd84f6c5377712c8 : q11EdgeS002G000082P02AtanH0 = N3.frac (193816403470578913504278823145960446276569990232747350901440919940294692690283202646990385282252376538883747215343367473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanH0_exact : hsum (-q11EdgeS002G000082P02AtanDown ^ 2) 0 6 = q11EdgeS002G000082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40878590715 : Int) * (40878590715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P02AtanDown ^ 2) = (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) := pow_two q11EdgeS002G000082P02AtanDown
  have hBridge8 : (q11EdgeS002G000082P02AtanDown ^ 2) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P02AtanDown ^ 2)) = N3.frac (-1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P02AtanH0 = N3.frac (193816403470578913504278823145960446276569990232747350901440919940294692690283202646990385282252376538883747215343367473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cd84f6c5377712c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P02AtanH1 = N3.frac (640341891721133016722172617965728911090551954560778524821141177819599700142876460151881538098037) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d54357f6245e5a8d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1671059178844484211225 : Int) * (640341891721133016722172617965728911090551954560778524821141177819599700142876460151881538098037 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-356683065253080053832286467547282554862964892106370278208269955828224199655051246059118821820487739011315520888621775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH1) = N3.frac (-356683065253080053832286467547282554862964892106370278208269955828224199655051246059118821820487739011315520888621775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-356683065253080053832286467547282554862964892106370278208269955828224199655051246059118821820487739011315520888621775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193816403470578913504278823145960446276569990232747350901440919940294692690283202646990385282252376538883747215343367473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH1)) = N3.frac (193816403470578913504278823145960446276569990232747350901440919940294692690283202646990385282252376538883747215343367473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193816403470578913504278823145960446276569990232747350901440919940294692690283202646990385282252376538883747215343367473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193816403470578913504278823145960446276569990232747350901440919940294692690283202646990385282252376538883747215343367473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P02AtanDown ^ 2)) * q11EdgeS002G000082P02AtanH1)) = q11EdgeS002G000082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P02AtanDown ^ 2) 0 5 q11EdgeS002G000082P02AtanH1 q11EdgeS002G000082P02AtanH0 q11EdgeS002G000082P02AtanH1_exact hBridge33
theorem q11EdgeS002G000082P02AtanP0_exact : (q11EdgeS002G000082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G000082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_271a5e50db48401b : q11EdgeS002G000082P02AtanP1 = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanP1_exact : (q11EdgeS002G000082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G000082P02AtanP1 = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_271a5e50db48401b
  have hBridge2 : q11EdgeS002G000082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40878590715 : Int) * (40878590715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P02AtanDown ^ 2) = (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) := pow_two q11EdgeS002G000082P02AtanDown
  have hBridge10 : (q11EdgeS002G000082P02AtanDown ^ 2) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1671059178844484211225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P02AtanP0 * (q11EdgeS002G000082P02AtanDown ^ 2)) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1671059178844484211225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1671059178844484211225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P02AtanP0 * (q11EdgeS002G000082P02AtanDown ^ 2)) = q11EdgeS002G000082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P02AtanDown ^ 2) 0 q11EdgeS002G000082P02AtanP0 q11EdgeS002G000082P02AtanP1 q11EdgeS002G000082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d26469509500b078 : q11EdgeS002G000082P02AtanP2 = N3.frac (2792438779200401868400407329108310416000625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanP2_exact : (q11EdgeS002G000082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G000082P02AtanP2 = N3.frac (2792438779200401868400407329108310416000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d26469509500b078
  have hBridge2 : q11EdgeS002G000082P02AtanP1 = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_271a5e50db48401b
  have hBridge3 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40878590715 : Int) * (40878590715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P02AtanDown ^ 2) = (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) := pow_two q11EdgeS002G000082P02AtanDown
  have hBridge10 : (q11EdgeS002G000082P02AtanDown ^ 2) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1671059178844484211225 : Int) * (1671059178844484211225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2792438779200401868400407329108310416000625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P02AtanP1 * (q11EdgeS002G000082P02AtanDown ^ 2)) = N3.frac (2792438779200401868400407329108310416000625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2792438779200401868400407329108310416000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2792438779200401868400407329108310416000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P02AtanP1 * (q11EdgeS002G000082P02AtanDown ^ 2)) = q11EdgeS002G000082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P02AtanDown ^ 2) 1 q11EdgeS002G000082P02AtanP1 q11EdgeS002G000082P02AtanP2 q11EdgeS002G000082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_428e0fdbf5b8cdf0 : q11EdgeS002G000082P02AtanP3 = N3.frac (4666330453344117503326002154284042912521582964234989422232015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanP3_exact : (q11EdgeS002G000082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G000082P02AtanP3 = N3.frac (4666330453344117503326002154284042912521582964234989422232015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_428e0fdbf5b8cdf0
  have hBridge2 : q11EdgeS002G000082P02AtanP2 = N3.frac (2792438779200401868400407329108310416000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d26469509500b078
  have hBridge3 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40878590715 : Int) * (40878590715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P02AtanDown ^ 2) = (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) := pow_two q11EdgeS002G000082P02AtanDown
  have hBridge10 : (q11EdgeS002G000082P02AtanDown ^ 2) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2792438779200401868400407329108310416000625 : Int) * (1671059178844484211225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4666330453344117503326002154284042912521582964234989422232015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P02AtanP2 * (q11EdgeS002G000082P02AtanDown ^ 2)) = N3.frac (4666330453344117503326002154284042912521582964234989422232015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4666330453344117503326002154284042912521582964234989422232015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4666330453344117503326002154284042912521582964234989422232015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P02AtanP2 * (q11EdgeS002G000082P02AtanDown ^ 2)) = q11EdgeS002G000082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P02AtanDown ^ 2) 2 q11EdgeS002G000082P02AtanP2 q11EdgeS002G000082P02AtanP3 q11EdgeS002G000082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f8e097244356d1a3 : q11EdgeS002G000082P02AtanP4 = N3.frac (7797714335582230738450865159254097171208253069058165488094109383375478444020000390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanP4_exact : (q11EdgeS002G000082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G000082P02AtanP4 = N3.frac (7797714335582230738450865159254097171208253069058165488094109383375478444020000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f8e097244356d1a3
  have hBridge2 : q11EdgeS002G000082P02AtanP3 = N3.frac (4666330453344117503326002154284042912521582964234989422232015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_428e0fdbf5b8cdf0
  have hBridge3 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40878590715 : Int) * (40878590715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P02AtanDown ^ 2) = (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) := pow_two q11EdgeS002G000082P02AtanDown
  have hBridge10 : (q11EdgeS002G000082P02AtanDown ^ 2) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4666330453344117503326002154284042912521582964234989422232015625 : Int) * (1671059178844484211225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7797714335582230738450865159254097171208253069058165488094109383375478444020000390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P02AtanP3 * (q11EdgeS002G000082P02AtanDown ^ 2)) = N3.frac (7797714335582230738450865159254097171208253069058165488094109383375478444020000390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7797714335582230738450865159254097171208253069058165488094109383375478444020000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7797714335582230738450865159254097171208253069058165488094109383375478444020000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P02AtanP3 * (q11EdgeS002G000082P02AtanDown ^ 2)) = q11EdgeS002G000082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P02AtanDown ^ 2) 3 q11EdgeS002G000082P02AtanP3 q11EdgeS002G000082P02AtanP4 q11EdgeS002G000082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b9e81dafbd0dad4e : q11EdgeS002G000082P02AtanP5 = N3.frac (13030442114481905289244070802698618854482918899373620627956281548684184965209492910122711754251145009765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanP5_exact : (q11EdgeS002G000082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G000082P02AtanP5 = N3.frac (13030442114481905289244070802698618854482918899373620627956281548684184965209492910122711754251145009765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b9e81dafbd0dad4e
  have hBridge2 : q11EdgeS002G000082P02AtanP4 = N3.frac (7797714335582230738450865159254097171208253069058165488094109383375478444020000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f8e097244356d1a3
  have hBridge3 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40878590715 : Int) * (40878590715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P02AtanDown ^ 2) = (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) := pow_two q11EdgeS002G000082P02AtanDown
  have hBridge10 : (q11EdgeS002G000082P02AtanDown ^ 2) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7797714335582230738450865159254097171208253069058165488094109383375478444020000390625 : Int) * (1671059178844484211225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13030442114481905289244070802698618854482918899373620627956281548684184965209492910122711754251145009765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P02AtanP4 * (q11EdgeS002G000082P02AtanDown ^ 2)) = N3.frac (13030442114481905289244070802698618854482918899373620627956281548684184965209492910122711754251145009765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13030442114481905289244070802698618854482918899373620627956281548684184965209492910122711754251145009765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13030442114481905289244070802698618854482918899373620627956281548684184965209492910122711754251145009765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P02AtanP4 * (q11EdgeS002G000082P02AtanDown ^ 2)) = q11EdgeS002G000082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P02AtanDown ^ 2) 4 q11EdgeS002G000082P02AtanP4 q11EdgeS002G000082P02AtanP5 q11EdgeS002G000082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a742268c06625b4d : q11EdgeS002G000082P02AtanP6 = N3.frac (21774639899806717179479322134653788813032523815752868023409644827252810716987519197163429270277064439324561519281268750244140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanP6_exact : (q11EdgeS002G000082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G000082P02AtanP6 = N3.frac (21774639899806717179479322134653788813032523815752868023409644827252810716987519197163429270277064439324561519281268750244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a742268c06625b4d
  have hBridge2 : q11EdgeS002G000082P02AtanP5 = N3.frac (13030442114481905289244070802698618854482918899373620627956281548684184965209492910122711754251145009765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b9e81dafbd0dad4e
  have hBridge3 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40878590715 : Int) * (40878590715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1671059178844484211225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P02AtanDown ^ 2) = (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanDown) := pow_two q11EdgeS002G000082P02AtanDown
  have hBridge10 : (q11EdgeS002G000082P02AtanDown ^ 2) = N3.frac (1671059178844484211225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13030442114481905289244070802698618854482918899373620627956281548684184965209492910122711754251145009765625 : Int) * (1671059178844484211225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (21774639899806717179479322134653788813032523815752868023409644827252810716987519197163429270277064439324561519281268750244140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P02AtanP5 * (q11EdgeS002G000082P02AtanDown ^ 2)) = N3.frac (21774639899806717179479322134653788813032523815752868023409644827252810716987519197163429270277064439324561519281268750244140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21774639899806717179479322134653788813032523815752868023409644827252810716987519197163429270277064439324561519281268750244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (21774639899806717179479322134653788813032523815752868023409644827252810716987519197163429270277064439324561519281268750244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P02AtanP5 * (q11EdgeS002G000082P02AtanDown ^ 2)) = q11EdgeS002G000082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P02AtanDown ^ 2) 5 q11EdgeS002G000082P02AtanP5 q11EdgeS002G000082P02AtanP6 q11EdgeS002G000082P02AtanP5_exact hBridge19
def q11EdgeS002G000082P02AtanSeries : QI := ⟨((31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665 : Rat) / (1001 * 2 ^ 507)), ((31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G000082P02AtanShifted : QI := ⟨((31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665 : Rat) / (1001 * 2 ^ 507)), ((31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G000082P02AtanPositive : QI := ⟨((59860523170062153227768832369087830365557843724086557317529878906694499079041524928839546552366594205103014037643392561877160110438797128641048329236234872751576523795969 : Rat) / (95462799072265625 * 2 ^ 507)), ((59860523170098544578892344439606306416603681466917426371642167147367330933270329806785615241721699729744966999564546251547722152492304875448670372286139476347852271849983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G000082P02AtanValue : QI := ⟨((411375456815 : Rat) / 274877906944), ((822750913631 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b5e64ad7e638d75f : q11EdgeS002G000082P02AtanSeries.lo = N3.frac (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff66299299557958 : q11EdgeS002G000082P02AtanSeries.hi = N3.frac (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanSeries_exact : atser q11EdgeS002G000082P02AtanRatio = q11EdgeS002G000082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082P02AtanRatio q11EdgeS002G000082P02AtanDown q11EdgeS002G000082P02AtanUp q11EdgeS002G000082P02AtanH0 q11EdgeS002G000082P02AtanP6 q11EdgeS002G000082P02AtanSeries
    q11EdgeS002G000082P02AtanDown_exact q11EdgeS002G000082P02AtanUp_exact q11EdgeS002G000082P02AtanH0_exact q11EdgeS002G000082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P02AtanDown = N3.frac (40878590715) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G000082P02AtanUp = N3.frac (81757181431) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082P02AtanH0 = N3.frac (193816403470578913504278823145960446276569990232747350901440919940294692690283202646990385282252376538883747215343367473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cd84f6c5377712c8
  have hBridge7 : q11EdgeS002G000082P02AtanP6 = N3.frac (21774639899806717179479322134653788813032523815752868023409644827252810716987519197163429270277064439324561519281268750244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a742268c06625b4d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (40878590715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40878590715 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (40878590715 : Int) * (193816403470578913504278823145960446276569990232747350901440919940294692690283202646990385282252376538883747215343367473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (7922941431327100949250800412625585788918650324776026547500489669992388978972789298445724586493354653869096985381542487118610813195 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanH0) = N3.frac (7922941431327100949250800412625585788918650324776026547500489669992388978972789298445724586493354653869096985381542487118610813195) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40878590715 : Int) * (21774639899806717179479322134653788813032523815752868023409644827252810716987519197163429270277064439324561519281268750244140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (890116592430707399187694406348152351112002199047651561516373909676784527133098495024049214105507231866829701393537566207149780936279296875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanP6) = N3.frac (890116592430707399187694406348152351112002199047651561516373909676784527133098495024049214105507231866829701393537566207149780936279296875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (890116592430707399187694406348152351112002199047651561516373909676784527133098495024049214105507231866829701393537566207149780936279296875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (890116592430707399187694406348152351112002199047651561516373909676784527133098495024049214105507231866829701393537566207149780936279296875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanP6) / (13 : Rat)) = N3.frac (890116592430707399187694406348152351112002199047651561516373909676784527133098495024049214105507231866829701393537566207149780936279296875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((7922941431327100949250800412625585788918650324776026547500489669992388978972789298445724586493354653869096985381542487118610813195 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (890116592430707399187694406348152351112002199047651561516373909676784527133098495024049214105507231866829701393537566207149780936279296875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanH0) - ((q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanP6) / (13 : Rat))) = N3.frac (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((7922941431327100949250800412625585788918650324776026547500489669992388978972789298445724586493354653869096985381542487118610813195 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (890116592430707399187694406348152351112002199047651561516373909676784527133098495024049214105507231866829701393537566207149780936279296875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (31129307506783979395717217293996058436459252969468431487312182936893482038277263984052077510035767805647612729757481802717524407686011483530577690289434415 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanH0) + ((q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanP6) / (13 : Rat))) = N3.frac (31129307506783979395717217293996058436459252969468431487312182936893482038277263984052077510035767805647612729757481802717524407686011483530577690289434415) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((81757181431 : Int) * 549755813888 - (40878590715 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G000082P02AtanUp - q11EdgeS002G000082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((31129307506783979395717217293996058436459252969468431487312182936893482038277263984052077510035767805647612729757481802717524407686011483530577690289434415 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanH0) + ((q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P02AtanUp - q11EdgeS002G000082P02AtanDown)) = N3.frac (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082P02AtanSeries.lo = N3.frac (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5e64ad7e638d75f
  have hBridge52 : q11EdgeS002G000082P02AtanSeries.hi = N3.frac (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff66299299557958
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanH0) - ((q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanP6) / (13 : Rat))) = q11EdgeS002G000082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanH0) + ((q11EdgeS002G000082P02AtanDown * q11EdgeS002G000082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P02AtanUp - q11EdgeS002G000082P02AtanDown)) = q11EdgeS002G000082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c1f581106df18454 : q11EdgeS002G000082P02AtanShifted.lo = N3.frac (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76366afadf6667ad : q11EdgeS002G000082P02AtanShifted.hi = N3.frac (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanShifted_exact : atanS q11EdgeS002G000082P02AtanReduced = q11EdgeS002G000082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082P02AtanReduced q11EdgeS002G000082P02AtanRatio q11EdgeS002G000082P02AtanIndex q11EdgeS002G000082P02AtanSeries q11EdgeS002G000082P02AtanShifted
    q11EdgeS002G000082P02AtanIndex_exact q11EdgeS002G000082P02AtanRatio_exact q11EdgeS002G000082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P02AtanSeries.lo = N3.frac (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5e64ad7e638d75f
  have hBridge5 : q11EdgeS002G000082P02AtanSeries.hi = N3.frac (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff66299299557958
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082P02AtanSeries.lo) = N3.frac (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082P02AtanSeries.hi) = N3.frac (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082P02AtanShifted.lo = N3.frac (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1f581106df18454
  have hBridge17 : q11EdgeS002G000082P02AtanShifted.hi = N3.frac (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76366afadf6667ad
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082P02AtanSeries.lo) = q11EdgeS002G000082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082P02AtanSeries.hi) = q11EdgeS002G000082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6c5132b38ded9fe6 : q11EdgeS002G000082P02AtanPositive.lo = N3.frac (59860523170062153227768832369087830365557843724086557317529878906694499079041524928839546552366594205103014037643392561877160110438797128641048329236234872751576523795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f339918afcf79ec : q11EdgeS002G000082P02AtanPositive.hi = N3.frac (59860523170098544578892344439606306416603681466917426371642167147367330933270329806785615241721699729744966999564546251547722152492304875448670372286139476347852271849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P02AtanPositive_exact : atanP q11EdgeS002G000082P02AtanMagnitude = q11EdgeS002G000082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082P02AtanMagnitude q11EdgeS002G000082P02AtanReduced q11EdgeS002G000082P02AtanShifted q11EdgeS002G000082P02AtanPositive
    q11EdgeS002G000082P02AtanReduced_exact q11EdgeS002G000082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P02AtanMagnitude = N3.frac (148743360763039459181) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (1 : Int) * 11060217668750000000 < (148743360763039459181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137683143094289459180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082P02AtanShifted.lo = N3.frac (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1f581106df18454
  have hBridge24 : q11EdgeS002G000082P02AtanShifted.hi = N3.frac (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76366afadf6667ad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (31129307507165433289621795934573814640929829076896940610945927580693532833758831014149561077631034701297827019690463584706358395664324889738459474175127343 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59860523170062153227768832369087830365557843724086557317529878906694499079041524928839546552366594205103014037643392561877160110438797128641048329236234872751576523795969 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P02AtanShifted.hi) = N3.frac (59860523170062153227768832369087830365557843724086557317529878906694499079041524928839546552366594205103014037643392561877160110438797128641048329236234872751576523795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (31129307506783842317761982965056583531520675354006360238973529598553008516695173759234899012867534102068640481643774310943509802900815582464313503277715665 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59860523170098544578892344439606306416603681466917426371642167147367330933270329806785615241721699729744966999564546251547722152492304875448670372286139476347852271849983 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P02AtanShifted.lo) = N3.frac (59860523170098544578892344439606306416603681466917426371642167147367330933270329806785615241721699729744966999564546251547722152492304875448670372286139476347852271849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082P02AtanPositive.lo = N3.frac (59860523170062153227768832369087830365557843724086557317529878906694499079041524928839546552366594205103014037643392561877160110438797128641048329236234872751576523795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c5132b38ded9fe6
  have hBridge46 : q11EdgeS002G000082P02AtanPositive.hi = N3.frac (59860523170098544578892344439606306416603681466917426371642167147367330933270329806785615241721699729744966999564546251547722152492304875448670372286139476347852271849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f339918afcf79ec
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59860523170062153227768832369087830365557843724086557317529878906694499079041524928839546552366594205103014037643392561877160110438797128641048329236234872751576523795969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59860523170062153227768832369087830365557843724086557317529878906694499079041524928839546552366594205103014037643392561877160110438797128641048329236234872751576523795969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P02AtanShifted.hi) = q11EdgeS002G000082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59860523170098544578892344439606306416603681466917426371642167147367330933270329806785615241721699729744966999564546251547722152492304875448670372286139476347852271849983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59860523170098544578892344439606306416603681466917426371642167147367330933270329806785615241721699729744966999564546251547722152492304875448670372286139476347852271849983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P02AtanShifted.lo) = q11EdgeS002G000082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082P02AtanValue_exact : atanI q11EdgeS002G000082P02AtanArgument = q11EdgeS002G000082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082P02AtanArgument q11EdgeS002G000082P02AtanMagnitude q11EdgeS002G000082P02AtanPositive q11EdgeS002G000082P02AtanValue
    q11EdgeS002G000082P02AtanMagnitude_exact q11EdgeS002G000082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P02AtanArgument = N3.frac (148743360763039459181) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (0 : Int) * 11060217668750000000 ≤ (148743360763039459181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148743360763039459181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P02AtanPositive.lo = N3.frac (59860523170062153227768832369087830365557843724086557317529878906694499079041524928839546552366594205103014037643392561877160110438797128641048329236234872751576523795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c5132b38ded9fe6
  have hBridge10 : q11EdgeS002G000082P02AtanPositive.hi = N3.frac (59860523170098544578892344439606306416603681466917426371642167147367330933270329806785615241721699729744966999564546251547722152492304875448670372286139476347852271849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f339918afcf79ec
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1645501827260 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59860523170062153227768832369087830365557843724086557317529878906694499079041524928839546552366594205103014037643392561877160110438797128641048329236234872751576523795969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29841914964968224624606440895754288640273614230329910773763118409432068993126261024691737782233100183645281795070202385333598986491441553082930881214131749133473697234944 rfl
  have hInt13 : (59860523170062153227768832369087830365557843724086557317529878906694499079041524928839546552366594205103014037643392561877160110438797128641048329236234872751576523795969 : Int) * 1099511627776 < ((1645501827260 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10156424860520520637639688090139592602022024052007831587965087882855894022023631912785720255098809744431348708002156392501196836292143388889503885838668250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G000082P02AtanPositive.lo) = N3.frac (1645501827260) 1099511627776 := root129_rdn_cert (1645501827260 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1645501827262 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59860523170098544578892344439606306416603681466917426371642167147367330933270329806785615241721699729744966999564546251547722152492304875448670372286139476347852271849983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29856288850260202444114015078141931207524483895699638598323513619801706475547356259953238840225370997120888789545871654549671546782436688689854415818503023354471207927807 rfl
  have hInt17 : (59860523170098544578892344439606306416603681466917426371642167147367330933270329806785615241721699729744966999564546251547722152492304875448670372286139476347852271849983 : Int) * 1099511627776 ≤ (1645501827262 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10142050975228542818132113907751950034771154386638103763404692672486256539602536677524219197106538930955741713526487123285124276001148253282580351234296976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G000082P02AtanPositive.hi) = N3.frac (1645501827262) 1099511627776 := root129_rup_cert (1645501827262 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082P02AtanValue.lo = N3.frac (411375456815) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G000082P02AtanValue.hi = N3.frac (822750913631) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1645501827260 : Int) * 274877906944 = (411375456815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082P02AtanPositive.lo) = q11EdgeS002G000082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1645501827262 : Int) * 549755813888 = (822750913631 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082P02AtanPositive.hi) = q11EdgeS002G000082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082P02 : EV := ⟨⟨((-512725229615 : Rat) / 1099511627776), ((-128181307403 : Rat) / 274877906944)⟩, ⟨((1413652289953 : Rat) / 2199023255552), ((1413652289955 : Rat) / 2199023255552)⟩, ⟨((411375456815 : Rat) / 274877906944), ((822750913631 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G000082P02AtU_exact : edge q11EdgeS002G000082P02U q11EdgeS002G000082Y = q11EdgeS002G000082P02 := by
  refine q11Edge082_exact q11EdgeS002G000082P02U q11EdgeS002G000082Y q11EdgeS002G000082P02LogArgument q11EdgeS002G000082P02AtanArgument q11EdgeS002G000082P02LogValue q11EdgeS002G000082P02AtanValue q11EdgeS002G000082P02
    q11EdgeS002G000082P02LogArgument_exact q11EdgeS002G000082P02AtanArgument_exact q11EdgeS002G000082P02LogValue_exact q11EdgeS002G000082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P02U = N3.frac (148743360763039459181) (78423583877207845000) := rfl
  have hBridge5 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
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
  have hInt17 : 0 < (78423583877207845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78423583877207844999 rfl
  have hInt18 : (0 : Int) * 78423583877207845000 ≤ (148743360763039459181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148743360763039459181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082P02LogValue.lo = N3.frac (1413652289953) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G000082P02LogValue.hi = N3.frac (1413652289955) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1413652289953 : Int) * (2199023255552 : Int) = (1413652289953 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.lo) = N3.frac (1413652289953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1413652289955 : Int) * (2199023255552 : Int) = (1413652289955 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.hi) = N3.frac (1413652289955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082P02AtanValue.lo = N3.frac (411375456815) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G000082P02AtanValue.hi = N3.frac (822750913631) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1413652289953 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-785370965599 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.lo) - (1 : Rat)) = N3.frac (-785370965599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148743360763039459181 : Int) * (-785370965599 : Int) * (172455284729712933923654205440000 : Int) = (-116818716868908709487120715714419 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.lo) - (1 : Rat))) = N3.frac (-116818716868908709487120715714419) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269461382390176459255709696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (411375456815 : Int) * (269461382390176459255709696 : Int) = (56873776199442070000390625 : Int) * 15684716775441569 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082P02AtanValue.lo) = N3.frac (56873776199442070000390625) (269461382390176459255709696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269461382390176459255709696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-116818716868908709487120715714419 : Int) * 269461382390176459255709696 + (56873776199442070000390625 : Int) * 172455284729712933923654205440000) * (172455284729712933923654205440000 : Int) = (-80419500101265784686870715714419 : Int) * 172455284729712933923654205440000 * 269461382390176459255709696 := rfl
  have hBridge57 : ((q11EdgeS002G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P02AtanValue.lo)) = N3.frac (-80419500101265784686870715714419) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1413652289955 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-785370965597 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.hi) - (1 : Rat)) = N3.frac (-785370965597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (148743360763039459181 : Int) * (-785370965597 : Int) * (172455284729712933923654205440000 : Int) = (-116818716868611222765594636796057 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.hi) - (1 : Rat))) = N3.frac (-116818716868611222765594636796057) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (822750913631 : Int) * (538922764780352918511419392 : Int) = (113747552399022392721640625 : Int) * 15684716775441569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082P02AtanValue.hi) = N3.frac (113747552399022392721640625) (538922764780352918511419392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-116818716868611222765594636796057 : Int) * 538922764780352918511419392 + (113747552399022392721640625 : Int) * 172455284729712933923654205440000) * (172455284729712933923654205440000 : Int) = (-80419500100924057094669636796057 : Int) * 172455284729712933923654205440000 * 538922764780352918511419392 := rfl
  have hBridge77 : ((q11EdgeS002G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P02AtanValue.hi)) = N3.frac (-80419500100924057094669636796057) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172455284729712933923654205440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-512725229615 : Int) * 172455284729712933923654205440000 ≤ (-80419500101265784686870715714419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87327499965770273257404661497856 rfl
  have hInt80 : (-80419500101265784686870715714419 : Int) * 1099511627776 < ((-512725229615 : Int)+1) * 172455284729712933923654205440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85127784763942660666249543942143 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P02AtanValue.lo))) = N3.frac (-512725229615) 1099511627776 := root129_rdn_cert (-512725229615 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172455284729712933923654205440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-512725229612 : Int)-1) * 172455284729712933923654205440000 < (-80419500100924057094669636796057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118150391663325809641736286240767 rfl
  have hInt84 : (-80419500100924057094669636796057 : Int) * 1099511627776 ≤ (-512725229612 : Int) * 172455284729712933923654205440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54304893066387124281917919199232 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P02AtanValue.hi))) = N3.frac (-512725229612) 1099511627776 := root129_rup_cert (-512725229612 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082P02.g.lo = N3.frac (-512725229615) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-512725229615 : Int) * 1099511627776 = (-512725229615 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P02AtanValue.lo))) = q11EdgeS002G000082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082P02.g.hi = N3.frac (-128181307403) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-512725229612 : Int) * 274877906944 = (-128181307403 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P02AtanValue.hi))) = q11EdgeS002G000082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082P02.l.lo = N3.frac (1413652289953) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1413652289953 : Int) * 2199023255552 = (1413652289953 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.lo) = q11EdgeS002G000082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082P02.l.hi = N3.frac (1413652289955) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1413652289955 : Int) * 2199023255552 = (1413652289955 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P02LogValue.hi) = q11EdgeS002G000082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082P02.a.lo = N3.frac (411375456815) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (411375456815 : Int) * 274877906944 = (411375456815 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G000082P02AtanValue.lo = q11EdgeS002G000082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082P02.a.hi = N3.frac (822750913631) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (822750913631 : Int) * 549755813888 = (822750913631 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G000082P02AtanValue.hi = q11EdgeS002G000082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082P02_exact : edge (q11EdgeS002G000082X - pinnedEdge 2) q11EdgeS002G000082Y = q11EdgeS002G000082P02 := by
  rw [q11EdgeS002G000082P02U_exact]
  exact q11EdgeS002G000082P02AtU_exact

end Li2Lean.P0.Q11Data
end
