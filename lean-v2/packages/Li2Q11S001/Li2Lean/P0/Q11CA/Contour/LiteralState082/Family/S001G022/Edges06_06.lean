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
def q11EdgeS001G022082P06U : Rat := ((438672764914560339681 : Rat) / 313219209776942845000)
def q11EdgeS001G022082P06LogArgument : Rat := ((193612422175055737649363161485426103181761 : Rat) / 98106273373292528301859394396694025000000)
def q11EdgeS001G022082P06AtanArgument : Rat := ((438672764914560339681 : Rat) / 34331144712500000000)
theorem q11EdgeS001G022082P06U_exact : q11EdgeS001G022082X - pinnedEdge 6 = q11EdgeS001G022082P06U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 32 - (32 : Int) * 313219209776942845000) * (313219209776942845000 : Int) = (438672764914560339681 : Int) * 313219209776942845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G022082X - pinnedEdge 6) = N3.frac (438672764914560339681) (313219209776942845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082P06U = N3.frac (438672764914560339681) (313219209776942845000) := rfl
  have hInt9 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (438672764914560339681 : Int) * 313219209776942845000 = (438672764914560339681 : Int) * 313219209776942845000 := rfl
  have hBridge12 : (q11EdgeS001G022082X - pinnedEdge 6) = q11EdgeS001G022082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082P06LogArgument_exact : q11EdgeS001G022082P06U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082P06LogArgument := by
  have hBridge1 : q11EdgeS001G022082P06U = N3.frac (438672764914560339681) (313219209776942845000) := rfl
  have hInt2 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (438672764914560339681 : Int) * (438672764914560339681 : Int) * (98106273373292528301859394396694025000000 : Int) = (192433794677785120941706911485426103181761 : Int) * 313219209776942845000 * 313219209776942845000 := rfl
  have hBridge6 : (q11EdgeS001G022082P06U * q11EdgeS001G022082P06U) = N3.frac (192433794677785120941706911485426103181761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06U ^ 2) = (q11EdgeS001G022082P06U * q11EdgeS001G022082P06U) := pow_two q11EdgeS001G022082P06U
  have hBridge8 : (q11EdgeS001G022082P06U ^ 2) = N3.frac (192433794677785120941706911485426103181761) (98106273373292528301859394396694025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt10 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6866228942500000 : Int) * (6866228942500000 : Int) * (3924250934931701132074375775867761 : Int) = (47145099890824668306250000000000 : Int) * 62643841955388569 * 62643841955388569 := rfl
  have hBridge14 : (q11EdgeS001G022082Y * q11EdgeS001G022082Y) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G022082Y ^ 2) = (q11EdgeS001G022082Y * q11EdgeS001G022082Y) := pow_two q11EdgeS001G022082Y
  have hBridge16 : (q11EdgeS001G022082Y ^ 2) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := hBridge15.trans hBridge14
  have hInt17 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((192433794677785120941706911485426103181761 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 98106273373292528301859394396694025000000) * (98106273373292528301859394396694025000000 : Int) = (193612422175055737649363161485426103181761 : Int) * 98106273373292528301859394396694025000000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082P06U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (193612422175055737649363161485426103181761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082P06LogArgument = N3.frac (193612422175055737649363161485426103181761) (98106273373292528301859394396694025000000) := rfl
  have hInt23 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193612422175055737649363161485426103181761 : Int) * 98106273373292528301859394396694025000000 = (193612422175055737649363161485426103181761 : Int) * 98106273373292528301859394396694025000000 := rfl
  have hBridge26 : ((q11EdgeS001G022082P06U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082P06AtanArgument_exact : q11EdgeS001G022082P06U / q11EdgeS001G022082Y = q11EdgeS001G022082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G022082P06U = N3.frac (438672764914560339681) (313219209776942845000) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (438672764914560339681 : Int) * 62643841955388569 * (34331144712500000000 : Int) = (438672764914560339681 : Int) * 313219209776942845000 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082P06U / q11EdgeS001G022082Y) = N3.frac (438672764914560339681) (34331144712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082P06AtanArgument = N3.frac (438672764914560339681) (34331144712500000000) := rfl
  have hInt10 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (438672764914560339681 : Int) * 34331144712500000000 = (438672764914560339681 : Int) * 34331144712500000000 := rfl
  have hBridge13 : (q11EdgeS001G022082P06U / q11EdgeS001G022082Y) = q11EdgeS001G022082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082P06LogK : Int := 1
def q11EdgeS001G022082P06LogDown : Rat := ((542470685471 : Rat) / 549755813888)
def q11EdgeS001G022082P06LogUp : Rat := ((1084941370943 : Rat) / 1099511627776)
def q11EdgeS001G022082P06LogY : Rat := ((-7285128417 : Rat) / 1092226499359)
theorem q11EdgeS001G022082P06LogK_exact : logRed q11EdgeS001G022082P06LogArgument = q11EdgeS001G022082P06LogK := by
  have hBridge1 : q11EdgeS001G022082P06LogArgument = N3.frac (193612422175055737649363161485426103181761) (98106273373292528301859394396694025000000) := rfl
  have hInt2 : (98106273373292528301859394396694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (33500991611829821838349392788476136899841 : Int) * 193612422175055737649363161485426103181761 + (-66114101659459597366210055943630324221227 : Int) * 98106273373292528301859394396694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082P06LogArgument.num = (193612422175055737649363161485426103181761 : Int) ∧ q11EdgeS001G022082P06LogArgument.den = (98106273373292528301859394396694025000000 : Nat) := N3.canonical hInt2 (33500991611829821838349392788476136899841) (-66114101659459597366210055943630324221227) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 193612422175055737649363161485426103181761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (193612422175055737649363161485426103181761 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 193612422175055737649363161485426103181761 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98106273373292528301859394396694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98106273373292528301859394396694025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98106273373292528301859394396694025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196212546746585056603718788793388050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193612422175055737649363161485426103181761 : Int) * 1 * (196212546746585056603718788793388050000000 : Int) = (193612422175055737649363161485426103181761 : Int) * 98106273373292528301859394396694025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082P06LogArgument / pow2z (1 : Int)) = N3.frac (193612422175055737649363161485426103181761) (196212546746585056603718788793388050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (196212546746585056603718788793388050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196212546746585056603718788793388049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (193612422175055737649363161485426103181761 : Int) * 3 ≤ (4 : Int) * 196212546746585056603718788793388050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204012920461173013466785670717273890454717 rfl
  have hBridge42 : (q11EdgeS001G022082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (196212546746585056603718788793388050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196212546746585056603718788793388049999999 rfl
  have hInt45 : (2 : Int) * 196212546746585056603718788793388050000000 ≤ (193612422175055737649363161485426103181761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188412173031997099740651906869502209545283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G022082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G022082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 193612422175055737649363161485426103181761 : Int) - (Nat.log2 98106273373292528301859394396694025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G022082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G022082P06LogDown_exact : rdn (q11EdgeS001G022082P06LogArgument / pow2z q11EdgeS001G022082P06LogK) = q11EdgeS001G022082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G022082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P06LogArgument = N3.frac (193612422175055737649363161485426103181761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196212546746585056603718788793388050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193612422175055737649363161485426103181761 : Int) * 1 * (196212546746585056603718788793388050000000 : Int) = (193612422175055737649363161485426103181761 : Int) * 98106273373292528301859394396694025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P06LogArgument / pow2z q11EdgeS001G022082P06LogK) = N3.frac (193612422175055737649363161485426103181761) (196212546746585056603718788793388050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196212546746585056603718788793388050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1084941370942 : Int) * 196212546746585056603718788793388050000000 ≤ (193612422175055737649363161485426103181761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88399357930364485668227858338526804193536 rfl
  have hInt18 : (193612422175055737649363161485426103181761 : Int) * 1099511627776 < ((1084941370942 : Int)+1) * 196212546746585056603718788793388050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107813188816220570935490930454861245806463 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082P06LogArgument / pow2z q11EdgeS001G022082P06LogK)) = N3.frac (1084941370942) 1099511627776 := root129_rdn_cert (1084941370942 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P06LogDown = N3.frac (542470685471) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084941370942 : Int) * 549755813888 = (542470685471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082P06LogArgument / pow2z q11EdgeS001G022082P06LogK)) = q11EdgeS001G022082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P06LogUp_exact : rup (q11EdgeS001G022082P06LogArgument / pow2z q11EdgeS001G022082P06LogK) = q11EdgeS001G022082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G022082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P06LogArgument = N3.frac (193612422175055737649363161485426103181761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196212546746585056603718788793388050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193612422175055737649363161485426103181761 : Int) * 1 * (196212546746585056603718788793388050000000 : Int) = (193612422175055737649363161485426103181761 : Int) * 98106273373292528301859394396694025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P06LogArgument / pow2z q11EdgeS001G022082P06LogK) = N3.frac (193612422175055737649363161485426103181761) (196212546746585056603718788793388050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196212546746585056603718788793388050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1084941370943 : Int)-1) * 196212546746585056603718788793388050000000 < (193612422175055737649363161485426103181761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88399357930364485668227858338526804193535 rfl
  have hInt18 : (193612422175055737649363161485426103181761 : Int) * 1099511627776 ≤ (1084941370943 : Int) * 196212546746585056603718788793388050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107813188816220570935490930454861245806464 rfl
  have hBridge19 : (rup (q11EdgeS001G022082P06LogArgument / pow2z q11EdgeS001G022082P06LogK)) = N3.frac (1084941370943) 1099511627776 := root129_rup_cert (1084941370943 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P06LogUp = N3.frac (1084941370943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084941370943 : Int) * 1099511627776 = (1084941370943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082P06LogArgument / pow2z q11EdgeS001G022082P06LogK)) = q11EdgeS001G022082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P06LogY_exact : logCoordinate q11EdgeS001G022082P06LogDown = q11EdgeS001G022082P06LogY := by
  have hBridge1 : q11EdgeS001G022082P06LogDown = N3.frac (542470685471) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((542470685471 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-7285128417 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082P06LogDown - (1 : Rat)) = N3.frac (-7285128417) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((542470685471 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1092226499359 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082P06LogDown + (1 : Rat)) = N3.frac (1092226499359) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7285128417 : Int) * 549755813888 * (1092226499359 : Int) = (-7285128417 : Int) * 549755813888 * (1092226499359 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082P06LogDown - (1 : Rat)) / (q11EdgeS001G022082P06LogDown + (1 : Rat))) = N3.frac (-7285128417) (1092226499359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082P06LogDown = ((q11EdgeS001G022082P06LogDown - (1 : Rat)) / (q11EdgeS001G022082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082P06LogDown = N3.frac (-7285128417) (1092226499359) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt23 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7285128417 : Int) * 1092226499359 = (-7285128417 : Int) * 1092226499359 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082P06LogDown = q11EdgeS001G022082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082P06LogH0 : Rat := ((132891199313661390913079830125200223373831180083118245647789643497088308426995785117145589697855535039832077831309117229716 : Rat) / 132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055)
def q11EdgeS001G022082P06LogH1 : Rat := ((111397630980452039014155539673289921230882912833666400818309541011319123642944331192509490401325847 : Rat) / 334183972226177394716038697830682292978496373275227876729042264839185608184569980736385617667756965)
def q11EdgeS001G022082P06LogH2 : Rat := ((18675951642976761271583975600817899776415819853780683895162359614420412576 : Rat) / 93376790822749105321378940963247598734023417606652414870793115712655531255)
def q11EdgeS001G022082P06LogH3 : Rat := ((15655197445036700587530247180022112709314721824695 : Rat) / 109582590171343554759798264719750937702956984104397)
def q11EdgeS001G022082P06LogH4 : Rat := ((13123023642786641529852692 : Rat) / 118102913864299547113677219)
def q11EdgeS001G022082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P06LogP1 : Rat := ((53073096052180925889 : Rat) / 1192958725902015627410881)
def q11EdgeS001G022082P06LogP2 : Rat := ((2816753524564022580874413714633310440321 : Rat) / 1423150521705760451425951489866895294843597196161)
def q11EdgeS001G022082P06LogP3 : Rat := ((149493830364505535493770326348780580656564670713120058370369 : Rat) / 1697759833140892824025071653877229067891334865575498452196238467502827841)
def q11EdgeS001G022082P06LogP4 : Rat := ((7934100418143843760905281135990849660514663243728397361233204038207578902583041 : Rat) / 2025357407431378149794173926246559351384826504698350768054801605085973382936787762038700713137921)
def q11EdgeS001G022082P06LogP5 : Rat := ((421087273579797067646574854866824929659910388459525083397660363058631484588089582078741613089248449 : Rat) / 2416167792265546435166806637666843280060791578313361192639477065921162824393562692411659347497320699791397336006289118401)
def q11EdgeS001G022082P06LogP6 : Rat := ((22348405317051557247193619858058508853530394017431088820159713876915462130921481705318081365224338176618489659977196161 : Rat) / 2882388451026592243795258865661036257846731980221406766218974148373189204267842441684183959533898124003254748131921922363862682618355331684721281)
theorem q11EdgeS001G022082P06LogH6_exact : hsum (q11EdgeS001G022082P06LogY ^ 2) 6 0 = q11EdgeS001G022082P06LogH6 := by
  have hBridge1 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt2 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge6 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge8 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082P06LogH5_exact : hsum (q11EdgeS001G022082P06LogY ^ 2) 5 1 = q11EdgeS001G022082P06LogH5 := by
  have hBridge1 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt2 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge6 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge8 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53073096052180925889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1192958725902015627410881 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH6)) = q11EdgeS001G022082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P06LogY ^ 2) 5 0 q11EdgeS001G022082P06LogH6 q11EdgeS001G022082P06LogH5 q11EdgeS001G022082P06LogH6_exact hBridge32
theorem q11EdgeS001G022082P06LogH4_exact : hsum (q11EdgeS001G022082P06LogY ^ 2) 4 2 = q11EdgeS001G022082P06LogH4 := by
  have hBridge1 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt2 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge6 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge8 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P06LogH4 = N3.frac (13123023642786641529852692) (118102913864299547113677219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13122545984922171901519691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53073096052180925889 : Int) * (1 : Int) * (13122545984922171901519691 : Int) = (53073096052180925889 : Int) * 1192958725902015627410881 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH5) = N3.frac (53073096052180925889) (13122545984922171901519691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13122545984922171901519691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118102913864299547113677219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13122545984922171901519691 + (53073096052180925889 : Int) * 9) * (118102913864299547113677219 : Int) = (13123023642786641529852692 : Int) * 9 * 13122545984922171901519691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH5)) = N3.frac (13123023642786641529852692) (118102913864299547113677219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118102913864299547113677219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118102913864299547113677219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13123023642786641529852692 : Int) * 118102913864299547113677219 = (13123023642786641529852692 : Int) * 118102913864299547113677219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH5)) = q11EdgeS001G022082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P06LogY ^ 2) 4 1 q11EdgeS001G022082P06LogH5 q11EdgeS001G022082P06LogH4 q11EdgeS001G022082P06LogH5_exact hBridge32
theorem q11EdgeS001G022082P06LogH3_exact : hsum (q11EdgeS001G022082P06LogY ^ 2) 3 3 = q11EdgeS001G022082P06LogH3 := by
  have hBridge1 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt2 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge6 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge8 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P06LogH3 = N3.frac (15655197445036700587530247180022112709314721824695) (109582590171343554759798264719750937702956984104397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P06LogH4 = N3.frac (13123023642786641529852692) (118102913864299547113677219) := rfl
  have hInt19 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118102913864299547113677219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15654655738763364965685466388535848243279569157771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53073096052180925889 : Int) * (13123023642786641529852692 : Int) * (15654655738763364965685466388535848243279569157771 : Int) = (77386610476517406397255926609209433593238132 : Int) * 1192958725902015627410881 * 118102913864299547113677219 := rfl
  have hBridge23 : ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH4) = N3.frac (77386610476517406397255926609209433593238132) (15654655738763364965685466388535848243279569157771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15654655738763364965685466388535848243279569157771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109582590171343554759798264719750937702956984104397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15654655738763364965685466388535848243279569157771 + (77386610476517406397255926609209433593238132 : Int) * 7) * (109582590171343554759798264719750937702956984104397 : Int) = (15655197445036700587530247180022112709314721824695 : Int) * 7 * 15654655738763364965685466388535848243279569157771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH4)) = N3.frac (15655197445036700587530247180022112709314721824695) (109582590171343554759798264719750937702956984104397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109582590171343554759798264719750937702956984104397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109582590171343554759798264719750937702956984104397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15655197445036700587530247180022112709314721824695 : Int) * 109582590171343554759798264719750937702956984104397 = (15655197445036700587530247180022112709314721824695 : Int) * 109582590171343554759798264719750937702956984104397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH4)) = q11EdgeS001G022082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P06LogY ^ 2) 3 2 q11EdgeS001G022082P06LogH4 q11EdgeS001G022082P06LogH3 q11EdgeS001G022082P06LogH4_exact hBridge32
theorem q11EdgeS001G022082P06LogH2_exact : hsum (q11EdgeS001G022082P06LogY ^ 2) 2 4 = q11EdgeS001G022082P06LogH2 := by
  have hBridge1 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt2 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge6 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge8 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P06LogH2 = N3.frac (18675951642976761271583975600817899776415819853780683895162359614420412576) (93376790822749105321378940963247598734023417606652414870793115712655531255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P06LogH3 = N3.frac (15655197445036700587530247180022112709314721824695) (109582590171343554759798264719750937702956984104397) := rfl
  have hInt19 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109582590171343554759798264719750937702956984104397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18675358164549821064275788192649519746804683521330482974158623142531106251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53073096052180925889 : Int) * (15655197445036700587530247180022112709314721824695 : Int) * (18675358164549821064275788192649519746804683521330482974158623142531106251 : Int) = (118695685388041461637481633676005922227266490040184200747294377861265 : Int) * 1192958725902015627410881 * 109582590171343554759798264719750937702956984104397 := rfl
  have hBridge23 : ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH3) = N3.frac (118695685388041461637481633676005922227266490040184200747294377861265) (18675358164549821064275788192649519746804683521330482974158623142531106251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18675358164549821064275788192649519746804683521330482974158623142531106251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93376790822749105321378940963247598734023417606652414870793115712655531255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18675358164549821064275788192649519746804683521330482974158623142531106251 + (118695685388041461637481633676005922227266490040184200747294377861265 : Int) * 5) * (93376790822749105321378940963247598734023417606652414870793115712655531255 : Int) = (18675951642976761271583975600817899776415819853780683895162359614420412576 : Int) * 5 * 18675358164549821064275788192649519746804683521330482974158623142531106251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH3)) = N3.frac (18675951642976761271583975600817899776415819853780683895162359614420412576) (93376790822749105321378940963247598734023417606652414870793115712655531255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93376790822749105321378940963247598734023417606652414870793115712655531255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93376790822749105321378940963247598734023417606652414870793115712655531255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18675951642976761271583975600817899776415819853780683895162359614420412576 : Int) * 93376790822749105321378940963247598734023417606652414870793115712655531255 = (18675951642976761271583975600817899776415819853780683895162359614420412576 : Int) * 93376790822749105321378940963247598734023417606652414870793115712655531255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH3)) = q11EdgeS001G022082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P06LogY ^ 2) 2 3 q11EdgeS001G022082P06LogH3 q11EdgeS001G022082P06LogH2 q11EdgeS001G022082P06LogH3_exact hBridge32
theorem q11EdgeS001G022082P06LogH1_exact : hsum (q11EdgeS001G022082P06LogY ^ 2) 1 5 = q11EdgeS001G022082P06LogH1 := by
  have hBridge1 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt2 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge6 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge8 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P06LogH1 = N3.frac (111397630980452039014155539673289921230882912833666400818309541011319123642944331192509490401325847) (334183972226177394716038697830682292978496373275227876729042264839185608184569980736385617667756965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P06LogH2 = N3.frac (18675951642976761271583975600817899776415819853780683895162359614420412576) (93376790822749105321378940963247598734023417606652414870793115712655531255) := rfl
  have hInt19 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93376790822749105321378940963247598734023417606652414870793115712655531255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111394657408725798238679565943560764326165457758409292243014088279728536061523326912128539222585655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53073096052180925889 : Int) * (18675951642976761271583975600817899776415819853780683895162359614420412576 : Int) * (111394657408725798238679565943560764326165457758409292243014088279728536061523326912128539222585655 : Int) = (991190575413591825324576576385634905818358419036191765150910530195860473668093460317059580064 : Int) * 1192958725902015627410881 * 93376790822749105321378940963247598734023417606652414870793115712655531255 := rfl
  have hBridge23 : ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH2) = N3.frac (991190575413591825324576576385634905818358419036191765150910530195860473668093460317059580064) (111394657408725798238679565943560764326165457758409292243014088279728536061523326912128539222585655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111394657408725798238679565943560764326165457758409292243014088279728536061523326912128539222585655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334183972226177394716038697830682292978496373275227876729042264839185608184569980736385617667756965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111394657408725798238679565943560764326165457758409292243014088279728536061523326912128539222585655 + (991190575413591825324576576385634905818358419036191765150910530195860473668093460317059580064 : Int) * 3) * (334183972226177394716038697830682292978496373275227876729042264839185608184569980736385617667756965 : Int) = (111397630980452039014155539673289921230882912833666400818309541011319123642944331192509490401325847 : Int) * 3 * 111394657408725798238679565943560764326165457758409292243014088279728536061523326912128539222585655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH2)) = N3.frac (111397630980452039014155539673289921230882912833666400818309541011319123642944331192509490401325847) (334183972226177394716038697830682292978496373275227876729042264839185608184569980736385617667756965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334183972226177394716038697830682292978496373275227876729042264839185608184569980736385617667756965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334183972226177394716038697830682292978496373275227876729042264839185608184569980736385617667756965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111397630980452039014155539673289921230882912833666400818309541011319123642944331192509490401325847 : Int) * 334183972226177394716038697830682292978496373275227876729042264839185608184569980736385617667756965 = (111397630980452039014155539673289921230882912833666400818309541011319123642944331192509490401325847 : Int) * 334183972226177394716038697830682292978496373275227876729042264839185608184569980736385617667756965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH2)) = q11EdgeS001G022082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P06LogY ^ 2) 1 4 q11EdgeS001G022082P06LogH2 q11EdgeS001G022082P06LogH1 q11EdgeS001G022082P06LogH2_exact hBridge32
theorem q11EdgeS001G022082P06LogH0_exact : hsum (q11EdgeS001G022082P06LogY ^ 2) 0 6 = q11EdgeS001G022082P06LogH0 := by
  have hBridge1 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt2 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge6 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge8 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P06LogH0 = N3.frac (132891199313661390913079830125200223373831180083118245647789643497088308426995785117145589697855535039832077831309117229716) (132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P06LogH1 = N3.frac (111397630980452039014155539673289921230882912833666400818309541011319123642944331192509490401325847) (334183972226177394716038697830682292978496373275227876729042264839185608184569980736385617667756965) := rfl
  have hInt19 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (334183972226177394716038697830682292978496373275227876729042264839185608184569980736385617667756965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53073096052180925889 : Int) * (111397630980452039014155539673289921230882912833666400818309541011319123642944331192509490401325847 : Int) * (132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055 : Int) = (1970739056336978905465053523842970487643275883380052618404871424353085349837034504325585502896551305224350963215717661 : Int) * 1192958725902015627410881 * 334183972226177394716038697830682292978496373275227876729042264839185608184569980736385617667756965 := rfl
  have hBridge23 : ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH1) = N3.frac (1970739056336978905465053523842970487643275883380052618404871424353085349837034504325585502896551305224350963215717661) (132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055 + (1970739056336978905465053523842970487643275883380052618404871424353085349837034504325585502896551305224350963215717661 : Int) * 1) * (132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055 : Int) = (132891199313661390913079830125200223373831180083118245647789643497088308426995785117145589697855535039832077831309117229716 : Int) * 1 * 132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH1)) = N3.frac (132891199313661390913079830125200223373831180083118245647789643497088308426995785117145589697855535039832077831309117229716) (132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132891199313661390913079830125200223373831180083118245647789643497088308426995785117145589697855535039832077831309117229716 : Int) * 132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055 = (132891199313661390913079830125200223373831180083118245647789643497088308426995785117145589697855535039832077831309117229716 : Int) * 132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P06LogY ^ 2) * q11EdgeS001G022082P06LogH1)) = q11EdgeS001G022082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P06LogY ^ 2) 0 5 q11EdgeS001G022082P06LogH1 q11EdgeS001G022082P06LogH0 q11EdgeS001G022082P06LogH1_exact hBridge32
theorem q11EdgeS001G022082P06LogP0_exact : (q11EdgeS001G022082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P06LogP0 := by
  have hBridge1 : q11EdgeS001G022082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082P06LogP1_exact : (q11EdgeS001G022082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P06LogP1 := by
  have hBridge1 : q11EdgeS001G022082P06LogP1 = N3.frac (53073096052180925889) (1192958725902015627410881) := rfl
  have hBridge2 : q11EdgeS001G022082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt4 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge8 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge10 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (53073096052180925889 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1 * 1192958725902015627410881 := rfl
  have hBridge15 : (q11EdgeS001G022082P06LogP0 * (q11EdgeS001G022082P06LogY ^ 2)) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53073096052180925889 : Int) * 1192958725902015627410881 = (53073096052180925889 : Int) * 1192958725902015627410881 := rfl
  have hBridge19 : (q11EdgeS001G022082P06LogP0 * (q11EdgeS001G022082P06LogY ^ 2)) = q11EdgeS001G022082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P06LogY ^ 2) 0 q11EdgeS001G022082P06LogP0 q11EdgeS001G022082P06LogP1 q11EdgeS001G022082P06LogP0_exact hBridge19
theorem q11EdgeS001G022082P06LogP2_exact : (q11EdgeS001G022082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P06LogP2 := by
  have hBridge1 : q11EdgeS001G022082P06LogP2 = N3.frac (2816753524564022580874413714633310440321) (1423150521705760451425951489866895294843597196161) := rfl
  have hBridge2 : q11EdgeS001G022082P06LogP1 = N3.frac (53073096052180925889) (1192958725902015627410881) := rfl
  have hBridge3 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt4 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge8 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge10 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge9.trans hBridge8
  have hInt11 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1423150521705760451425951489866895294843597196161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53073096052180925889 : Int) * (53073096052180925889 : Int) * (1423150521705760451425951489866895294843597196161 : Int) = (2816753524564022580874413714633310440321 : Int) * 1192958725902015627410881 * 1192958725902015627410881 := rfl
  have hBridge15 : (q11EdgeS001G022082P06LogP1 * (q11EdgeS001G022082P06LogY ^ 2)) = N3.frac (2816753524564022580874413714633310440321) (1423150521705760451425951489866895294843597196161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1423150521705760451425951489866895294843597196161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1423150521705760451425951489866895294843597196161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2816753524564022580874413714633310440321 : Int) * 1423150521705760451425951489866895294843597196161 = (2816753524564022580874413714633310440321 : Int) * 1423150521705760451425951489866895294843597196161 := rfl
  have hBridge19 : (q11EdgeS001G022082P06LogP1 * (q11EdgeS001G022082P06LogY ^ 2)) = q11EdgeS001G022082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P06LogY ^ 2) 1 q11EdgeS001G022082P06LogP1 q11EdgeS001G022082P06LogP2 q11EdgeS001G022082P06LogP1_exact hBridge19
theorem q11EdgeS001G022082P06LogP3_exact : (q11EdgeS001G022082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P06LogP3 := by
  have hBridge1 : q11EdgeS001G022082P06LogP3 = N3.frac (149493830364505535493770326348780580656564670713120058370369) (1697759833140892824025071653877229067891334865575498452196238467502827841) := rfl
  have hBridge2 : q11EdgeS001G022082P06LogP2 = N3.frac (2816753524564022580874413714633310440321) (1423150521705760451425951489866895294843597196161) := rfl
  have hBridge3 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt4 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge8 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge10 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge9.trans hBridge8
  have hInt11 : (1423150521705760451425951489866895294843597196161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1697759833140892824025071653877229067891334865575498452196238467502827841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2816753524564022580874413714633310440321 : Int) * (53073096052180925889 : Int) * (1697759833140892824025071653877229067891334865575498452196238467502827841 : Int) = (149493830364505535493770326348780580656564670713120058370369 : Int) * 1423150521705760451425951489866895294843597196161 * 1192958725902015627410881 := rfl
  have hBridge15 : (q11EdgeS001G022082P06LogP2 * (q11EdgeS001G022082P06LogY ^ 2)) = N3.frac (149493830364505535493770326348780580656564670713120058370369) (1697759833140892824025071653877229067891334865575498452196238467502827841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1697759833140892824025071653877229067891334865575498452196238467502827841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1697759833140892824025071653877229067891334865575498452196238467502827841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149493830364505535493770326348780580656564670713120058370369 : Int) * 1697759833140892824025071653877229067891334865575498452196238467502827841 = (149493830364505535493770326348780580656564670713120058370369 : Int) * 1697759833140892824025071653877229067891334865575498452196238467502827841 := rfl
  have hBridge19 : (q11EdgeS001G022082P06LogP2 * (q11EdgeS001G022082P06LogY ^ 2)) = q11EdgeS001G022082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P06LogY ^ 2) 2 q11EdgeS001G022082P06LogP2 q11EdgeS001G022082P06LogP3 q11EdgeS001G022082P06LogP2_exact hBridge19
theorem q11EdgeS001G022082P06LogP4_exact : (q11EdgeS001G022082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P06LogP4 := by
  have hBridge1 : q11EdgeS001G022082P06LogP4 = N3.frac (7934100418143843760905281135990849660514663243728397361233204038207578902583041) (2025357407431378149794173926246559351384826504698350768054801605085973382936787762038700713137921) := rfl
  have hBridge2 : q11EdgeS001G022082P06LogP3 = N3.frac (149493830364505535493770326348780580656564670713120058370369) (1697759833140892824025071653877229067891334865575498452196238467502827841) := rfl
  have hBridge3 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt4 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge8 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge10 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge9.trans hBridge8
  have hInt11 : (1697759833140892824025071653877229067891334865575498452196238467502827841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2025357407431378149794173926246559351384826504698350768054801605085973382936787762038700713137921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149493830364505535493770326348780580656564670713120058370369 : Int) * (53073096052180925889 : Int) * (2025357407431378149794173926246559351384826504698350768054801605085973382936787762038700713137921 : Int) = (7934100418143843760905281135990849660514663243728397361233204038207578902583041 : Int) * 1697759833140892824025071653877229067891334865575498452196238467502827841 * 1192958725902015627410881 := rfl
  have hBridge15 : (q11EdgeS001G022082P06LogP3 * (q11EdgeS001G022082P06LogY ^ 2)) = N3.frac (7934100418143843760905281135990849660514663243728397361233204038207578902583041) (2025357407431378149794173926246559351384826504698350768054801605085973382936787762038700713137921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2025357407431378149794173926246559351384826504698350768054801605085973382936787762038700713137921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2025357407431378149794173926246559351384826504698350768054801605085973382936787762038700713137921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7934100418143843760905281135990849660514663243728397361233204038207578902583041 : Int) * 2025357407431378149794173926246559351384826504698350768054801605085973382936787762038700713137921 = (7934100418143843760905281135990849660514663243728397361233204038207578902583041 : Int) * 2025357407431378149794173926246559351384826504698350768054801605085973382936787762038700713137921 := rfl
  have hBridge19 : (q11EdgeS001G022082P06LogP3 * (q11EdgeS001G022082P06LogY ^ 2)) = q11EdgeS001G022082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P06LogY ^ 2) 3 q11EdgeS001G022082P06LogP3 q11EdgeS001G022082P06LogP4 q11EdgeS001G022082P06LogP3_exact hBridge19
theorem q11EdgeS001G022082P06LogP5_exact : (q11EdgeS001G022082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P06LogP5 := by
  have hBridge1 : q11EdgeS001G022082P06LogP5 = N3.frac (421087273579797067646574854866824929659910388459525083397660363058631484588089582078741613089248449) (2416167792265546435166806637666843280060791578313361192639477065921162824393562692411659347497320699791397336006289118401) := rfl
  have hBridge2 : q11EdgeS001G022082P06LogP4 = N3.frac (7934100418143843760905281135990849660514663243728397361233204038207578902583041) (2025357407431378149794173926246559351384826504698350768054801605085973382936787762038700713137921) := rfl
  have hBridge3 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt4 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge8 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge10 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge9.trans hBridge8
  have hInt11 : (2025357407431378149794173926246559351384826504698350768054801605085973382936787762038700713137921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2416167792265546435166806637666843280060791578313361192639477065921162824393562692411659347497320699791397336006289118401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7934100418143843760905281135990849660514663243728397361233204038207578902583041 : Int) * (53073096052180925889 : Int) * (2416167792265546435166806637666843280060791578313361192639477065921162824393562692411659347497320699791397336006289118401 : Int) = (421087273579797067646574854866824929659910388459525083397660363058631484588089582078741613089248449 : Int) * 2025357407431378149794173926246559351384826504698350768054801605085973382936787762038700713137921 * 1192958725902015627410881 := rfl
  have hBridge15 : (q11EdgeS001G022082P06LogP4 * (q11EdgeS001G022082P06LogY ^ 2)) = N3.frac (421087273579797067646574854866824929659910388459525083397660363058631484588089582078741613089248449) (2416167792265546435166806637666843280060791578313361192639477065921162824393562692411659347497320699791397336006289118401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2416167792265546435166806637666843280060791578313361192639477065921162824393562692411659347497320699791397336006289118401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2416167792265546435166806637666843280060791578313361192639477065921162824393562692411659347497320699791397336006289118401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421087273579797067646574854866824929659910388459525083397660363058631484588089582078741613089248449 : Int) * 2416167792265546435166806637666843280060791578313361192639477065921162824393562692411659347497320699791397336006289118401 = (421087273579797067646574854866824929659910388459525083397660363058631484588089582078741613089248449 : Int) * 2416167792265546435166806637666843280060791578313361192639477065921162824393562692411659347497320699791397336006289118401 := rfl
  have hBridge19 : (q11EdgeS001G022082P06LogP4 * (q11EdgeS001G022082P06LogY ^ 2)) = q11EdgeS001G022082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P06LogY ^ 2) 4 q11EdgeS001G022082P06LogP4 q11EdgeS001G022082P06LogP5 q11EdgeS001G022082P06LogP4_exact hBridge19
theorem q11EdgeS001G022082P06LogP6_exact : (q11EdgeS001G022082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P06LogP6 := by
  have hBridge1 : q11EdgeS001G022082P06LogP6 = N3.frac (22348405317051557247193619858058508853530394017431088820159713876915462130921481705318081365224338176618489659977196161) (2882388451026592243795258865661036257846731980221406766218974148373189204267842441684183959533898124003254748131921922363862682618355331684721281) := rfl
  have hBridge2 : q11EdgeS001G022082P06LogP5 = N3.frac (421087273579797067646574854866824929659910388459525083397660363058631484588089582078741613089248449) (2416167792265546435166806637666843280060791578313361192639477065921162824393562692411659347497320699791397336006289118401) := rfl
  have hBridge3 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hInt4 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge8 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge10 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge9.trans hBridge8
  have hInt11 : (2416167792265546435166806637666843280060791578313361192639477065921162824393562692411659347497320699791397336006289118401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2882388451026592243795258865661036257846731980221406766218974148373189204267842441684183959533898124003254748131921922363862682618355331684721281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (421087273579797067646574854866824929659910388459525083397660363058631484588089582078741613089248449 : Int) * (53073096052180925889 : Int) * (2882388451026592243795258865661036257846731980221406766218974148373189204267842441684183959533898124003254748131921922363862682618355331684721281 : Int) = (22348405317051557247193619858058508853530394017431088820159713876915462130921481705318081365224338176618489659977196161 : Int) * 2416167792265546435166806637666843280060791578313361192639477065921162824393562692411659347497320699791397336006289118401 * 1192958725902015627410881 := rfl
  have hBridge15 : (q11EdgeS001G022082P06LogP5 * (q11EdgeS001G022082P06LogY ^ 2)) = N3.frac (22348405317051557247193619858058508853530394017431088820159713876915462130921481705318081365224338176618489659977196161) (2882388451026592243795258865661036257846731980221406766218974148373189204267842441684183959533898124003254748131921922363862682618355331684721281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2882388451026592243795258865661036257846731980221406766218974148373189204267842441684183959533898124003254748131921922363862682618355331684721281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2882388451026592243795258865661036257846731980221406766218974148373189204267842441684183959533898124003254748131921922363862682618355331684721281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22348405317051557247193619858058508853530394017431088820159713876915462130921481705318081365224338176618489659977196161 : Int) * 2882388451026592243795258865661036257846731980221406766218974148373189204267842441684183959533898124003254748131921922363862682618355331684721281 = (22348405317051557247193619858058508853530394017431088820159713876915462130921481705318081365224338176618489659977196161 : Int) * 2882388451026592243795258865661036257846731980221406766218974148373189204267842441684183959533898124003254748131921922363862682618355331684721281 := rfl
  have hBridge19 : (q11EdgeS001G022082P06LogP5 * (q11EdgeS001G022082P06LogY ^ 2)) = q11EdgeS001G022082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P06LogY ^ 2) 5 q11EdgeS001G022082P06LogP5 q11EdgeS001G022082P06LogP6 q11EdgeS001G022082P06LogP5_exact hBridge19
def q11EdgeS001G022082P06LogPositive : QI := ⟨((747455727119 : Rat) / 1099511627776), ((747455727121 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082P06LogPositive_exact : logPos q11EdgeS001G022082P06LogArgument q11EdgeS001G022082P06LogK = q11EdgeS001G022082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082P06LogArgument q11EdgeS001G022082P06LogK q11EdgeS001G022082P06LogDown q11EdgeS001G022082P06LogUp q11EdgeS001G022082P06LogY q11EdgeS001G022082P06LogH0 q11EdgeS001G022082P06LogP6 q11EdgeS001G022082P06LogPositive
    q11EdgeS001G022082P06LogDown_exact q11EdgeS001G022082P06LogUp_exact q11EdgeS001G022082P06LogY_exact q11EdgeS001G022082P06LogH0_exact q11EdgeS001G022082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P06LogDown = N3.frac (542470685471) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G022082P06LogUp = N3.frac (1084941370943) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082P06LogY = N3.frac (-7285128417) (1092226499359) := rfl
  have hBridge7 : q11EdgeS001G022082P06LogH0 = N3.frac (132891199313661390913079830125200223373831180083118245647789643497088308426995785117145589697855535039832077831309117229716) (132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055) := rfl
  have hBridge8 : q11EdgeS001G022082P06LogP6 = N3.frac (22348405317051557247193619858058508853530394017431088820159713876915462130921481705318081365224338176618489659977196161) (2882388451026592243795258865661036257846731980221406766218974148373189204267842441684183959533898124003254748131921922363862682618355331684721281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (542470685471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542470685470 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1092226499359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092226499358 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7285128417 : Int) * 1 < (0 : Int) * 1092226499359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7285128416 rfl
  have hBridge16 : q11EdgeS001G022082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G022082P06LogY) = N3.frac (7285128417) (1092226499359) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7285128417) (1092226499359))
  have hInt18 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7285128417 : Int) * (132891199313661390913079830125200223373831180083118245647789643497088308426995785117145589697855535039832077831309117229716 : Int) * (145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745 : Int) = (-968129452489165495256623447434628815115445144184169153339898905078937292479967564096143009434069802279419897117025782241388348439572 : Int) * 1092226499359 * 132889228574605053934174365071676380403343536807234865595171238625663955341645948082641264112352638488526853480345901512055 := rfl
  have hBridge22 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogH0) = N3.frac (-968129452489165495256623447434628815115445144184169153339898905078937292479967564096143009434069802279419897117025782241388348439572) (145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-968129452489165495256623447434628815115445144184169153339898905078937292479967564096143009434069802279419897117025782241388348439572 : Int) * (145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745 : Int) = (-1936258904978330990513246894869257630230890288368338306679797810157874584959935128192286018868139604558839794234051564482776696879144 : Int) * 1 * 145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogH0)) = N3.frac (-1936258904978330990513246894869257630230890288368338306679797810157874584959935128192286018868139604558839794234051564482776696879144) (145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2882388451026592243795258865661036257846731980221406766218974148373189204267842441684183959533898124003254748131921922363862682618355331684721281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3148221047657585256259596679162162885392309365915541138021746630521766709308036332696483346358289261275412224674424325984191512081621100123976460612240158879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7285128417 : Int) * (22348405317051557247193619858058508853530394017431088820159713876915462130921481705318081365224338176618489659977196161 : Int) * (3148221047657585256259596679162162885392309365915541138021746630521766709308036332696483346358289261275412224674424325984191512081621100123976460612240158879 : Int) = (162811002649886194355632533529037549297500364229594018502996534043306073476663460767158374577713981630501323989520539324484407137 : Int) * 1092226499359 * 2882388451026592243795258865661036257846731980221406766218974148373189204267842441684183959533898124003254748131921922363862682618355331684721281 := rfl
  have hBridge32 : ((-q11EdgeS001G022082P06LogY) * q11EdgeS001G022082P06LogP6) = N3.frac (162811002649886194355632533529037549297500364229594018502996534043306073476663460767158374577713981630501323989520539324484407137) (3148221047657585256259596679162162885392309365915541138021746630521766709308036332696483346358289261275412224674424325984191512081621100123976460612240158879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1092226499359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7285128417 : Int) * (-7285128417 : Int) * (1192958725902015627410881 : Int) = (53073096052180925889 : Int) * 1092226499359 * 1092226499359 := rfl
  have hBridge37 : (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) = N3.frac (53073096052180925889) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G022082P06LogY ^ 2) = (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogY) := pow_two q11EdgeS001G022082P06LogY
  have hBridge39 : (q11EdgeS001G022082P06LogY ^ 2) = N3.frac (53073096052180925889) (1192958725902015627410881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1192958725902015627410881 - (53073096052180925889 : Int) * 1) * (1192958725902015627410881 : Int) = (1192905652805963446484992 : Int) * 1 * 1192958725902015627410881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G022082P06LogY ^ 2)) = N3.frac (1192905652805963446484992) (1192958725902015627410881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3148221047657585256259596679162162885392309365915541138021746630521766709308036332696483346358289261275412224674424325984191512081621100123976460612240158879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1192958725902015627410881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3148080987624972231573087902715138474607299611608326054383266665766706123100651715269295492889481401393390351243475734139830266147424316509923666179106275328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1192905652805963446484992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (162811002649886194355632533529037549297500364229594018502996534043306073476663460767158374577713981630501323989520539324484407137 : Int) * 1192958725902015627410881 * (3148080987624972231573087902715138474607299611608326054383266665766706123100651715269295492889481401393390351243475734139830266147424316509923666179106275328 : Int) = (162811002649886194355632533529037549297500364229594018502996534043306073476663460767158374577713981630501323989520539324484407137 : Int) * 3148221047657585256259596679162162885392309365915541138021746630521766709308036332696483346358289261275412224674424325984191512081621100123976460612240158879 * (1192905652805963446484992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G022082P06LogY) * q11EdgeS001G022082P06LogP6) / ((1 : Rat) - (q11EdgeS001G022082P06LogY ^ 2))) = N3.frac (162811002649886194355632533529037549297500364229594018502996534043306073476663460767158374577713981630501323989520539324484407137) (3148080987624972231573087902715138474607299611608326054383266665766706123100651715269295492889481401393390351243475734139830266147424316509923666179106275328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3148080987624972231573087902715138474607299611608326054383266665766706123100651715269295492889481401393390351243475734139830266147424316509923666179106275328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1574040493812486115786543951357569237303649805804163027191633332883353061550325857634647746444740700696695175621737867069915133073712158254961833089553137664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (162811002649886194355632533529037549297500364229594018502996534043306073476663460767158374577713981630501323989520539324484407137 : Int) * (1574040493812486115786543951357569237303649805804163027191633332883353061550325857634647746444740700696695175621737867069915133073712158254961833089553137664 : Int) = (162811002649886194355632533529037549297500364229594018502996534043306073476663460767158374577713981630501323989520539324484407137 : Int) * 1 * 3148080987624972231573087902715138474607299611608326054383266665766706123100651715269295492889481401393390351243475734139830266147424316509923666179106275328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G022082P06LogY) * q11EdgeS001G022082P06LogP6) / ((1 : Rat) - (q11EdgeS001G022082P06LogY ^ 2)))) = N3.frac (162811002649886194355632533529037549297500364229594018502996534043306073476663460767158374577713981630501323989520539324484407137) (1574040493812486115786543951357569237303649805804163027191633332883353061550325857634647746444740700696695175621737867069915133073712158254961833089553137664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G022082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G022082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G022082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G022082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1084941370943 : Int) * 549755813888 - (542470685471 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G022082P06LogUp - q11EdgeS001G022082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084941370942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (542470685471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1084941370942 : Int) = (1 : Int) * 1099511627776 * (542470685471 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G022082P06LogUp - q11EdgeS001G022082P06LogDown) / q11EdgeS001G022082P06LogDown) = N3.frac (1) (1084941370942) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1574040493812486115786543951357569237303649805804163027191633332883353061550325857634647746444740700696695175621737867069915133073712158254961833089553137664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1936258904978330990513246894869257630230890288368338306679797810157874584959935128192286018868139604558839794234051564482776696879144 : Int) * 1574040493812486115786543951357569237303649805804163027191633332883353061550325857634647746444740700696695175621737867069915133073712158254961833089553137664 - (162811002649886194355632533529037549297500364229594018502996534043306073476663460767158374577713981630501323989520539324484407137 : Int) * 145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745) * (7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320 : Int) = (-104989736047478903475163768134368090882848350284781473688308644834608339256933897608079921728874813977867528984270678140749668938798105817999568419832663269 : Int) * 145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745 * 1574040493812486115786543951357569237303649805804163027191633332883353061550325857634647746444740700696695175621737867069915133073712158254961833089553137664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P06LogY) * q11EdgeS001G022082P06LogP6) / ((1 : Rat) - (q11EdgeS001G022082P06LogY ^ 2))))) = N3.frac (-104989736047478903475163768134368090882848350284781473688308644834608339256933897608079921728874813977867528984270678140749668938798105817999568419832663269) (7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G022082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (750560995966189439671775794676575297023606207754212869258705774728466540122187546555827973577852583263728702364796575102765623604637221457940022034432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-104989736047478903475163768134368090882848350284781473688308644834608339256933897608079921728874813977867528984270678140749668938798105817999568419832663269 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320) * (750560995966189439671775794676575297023606207754212869258705774728466540122187546555827973577852583263728702364796575102765623604637221457940022034432000000000000000000000 : Int) = (510236636716753487870351638929746394864649725118036188657239086190560477658065847204767718060570146487410966801120081526480564531964272414889853788641637126449932222143019 : Int) * 7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P06LogY) * q11EdgeS001G022082P06LogP6) / ((1 : Rat) - (q11EdgeS001G022082P06LogY ^ 2))))) + ((q11EdgeS001G022082P06LogK : Rat) * L2.lo)) = N3.frac (510236636716753487870351638929746394864649725118036188657239086190560477658065847204767718060570146487410966801120081526480564531964272414889853788641637126449932222143019) (750560995966189439671775794676575297023606207754212869258705774728466540122187546555827973577852583263728702364796575102765623604637221457940022034432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1574040493812486115786543951357569237303649805804163027191633332883353061550325857634647746444740700696695175621737867069915133073712158254961833089553137664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1936258904978330990513246894869257630230890288368338306679797810157874584959935128192286018868139604558839794234051564482776696879144 : Int) * 1574040493812486115786543951357569237303649805804163027191633332883353061550325857634647746444740700696695175621737867069915133073712158254961833089553137664 + (162811002649886194355632533529037549297500364229594018502996534043306073476663460767158374577713981630501323989520539324484407137 : Int) * 145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745) * (7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320 : Int) = (-104989736047478903475163766506258064383986406728456138397933151859604696960993712578114581295814079211232921312686932363609852633784865922794175174988591899 : Int) * 145145136928558871424512657580153574089667939666044104833546750018268988159911662739489925936037478806070934061705309716954817588272745 * 1574040493812486115786543951357569237303649805804163027191633332883353061550325857634647746444740700696695175621737867069915133073712158254961833089553137664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P06LogY) * q11EdgeS001G022082P06LogP6) / ((1 : Rat) - (q11EdgeS001G022082P06LogY ^ 2))))) = N3.frac (-104989736047478903475163766506258064383986406728456138397933151859604696960993712578114581295814079211232921312686932363609852633784865922794175174988591899) (7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1084941370942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-104989736047478903475163766506258064383986406728456138397933151859604696960993712578114581295814079211232921312686932363609852633784865922794175174988591899 : Int) * 1084941370942 + (1 : Int) * 7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320) * (7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320 : Int) = (-104989736040224868667523304063448455109283208481210910501318046789598252568085462900408902055493020306601728186259379920832290437725264954052042428479238939 : Int) * 7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320 * 1084941370942 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P06LogY) * q11EdgeS001G022082P06LogP6) / ((1 : Rat) - (q11EdgeS001G022082P06LogY ^ 2))))) + ((q11EdgeS001G022082P06LogUp - q11EdgeS001G022082P06LogDown) / q11EdgeS001G022082P06LogDown)) = N3.frac (-104989736040224868667523304063448455109283208481210910501318046789598252568085462900408902055493020306601728186259379920832290437725264954052042428479238939) (7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G022082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (750560995966189439671775794676575297023606207754212869258705774728466540122187546555827973577852583263728702364796575102765623604637221457940022034432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-104989736040224868667523304063448455109283208481210910501318046789598252568085462900408902055493020306601728186259379920832290437725264954052042428479238939 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320) * (750560995966189439671775794676575297023606207754212869258705774728466540122187546555827973577852583263728702364796575102765623604637221457940022034432000000000000000000000 : Int) = (510236636717445286539738566204448664070934997865110164160541550396686776736511911330981534224694961756827684285616675166178674576365587169308904163313762477523655935583701 : Int) * 7870202469062430578932719756787846186518249029020815135958166664416765307751629288173238732223703503483475878108689335349575665368560791274809165447765688320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P06LogY) * q11EdgeS001G022082P06LogP6) / ((1 : Rat) - (q11EdgeS001G022082P06LogY ^ 2))))) + ((q11EdgeS001G022082P06LogUp - q11EdgeS001G022082P06LogDown) / q11EdgeS001G022082P06LogDown)) + ((q11EdgeS001G022082P06LogK : Rat) * L2.hi)) = N3.frac (510236636717445286539738566204448664070934997865110164160541550396686776736511911330981534224694961756827684285616675166178674576365587169308904163313762477523655935583701) (750560995966189439671775794676575297023606207754212869258705774728466540122187546555827973577852583263728702364796575102765623604637221457940022034432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (750560995966189439671775794676575297023606207754212869258705774728466540122187546555827973577852583263728702364796575102765623604637221457940022034432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (747455727119 : Int) * 750560995966189439671775794676575297023606207754212869258705774728466540122187546555827973577852583263728702364796575102765623604637221457940022034432000000000000000000000 ≤ (510236636716753487870351638929746394864649725118036188657239086190560477658065847204767718060570146487410966801120081526480564531964272414889853788641637126449932222143019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320242128889440857231231050965691940155567299722768012843741180700180280133591155040392949021173434144077667263901017725864600514649113258754882671072121733343651764895744 rfl
  have hInt115 : (510236636716753487870351638929746394864649725118036188657239086190560477658065847204767718060570146487410966801120081526480564531964272414889853788641637126449932222143019 : Int) * 1099511627776 < ((747455727119 : Int)+1) * 750560995966189439671775794676575297023606207754212869258705774728466540122187546555827973577852583263728702364796575102765623604637221457940022034432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430318867076748582440544743710883356868038908031444856414964594028286259988596391515435024556679149119651035100895557376901023089988108199185139363359878266656348235104255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P06LogY) * q11EdgeS001G022082P06LogP6) / ((1 : Rat) - (q11EdgeS001G022082P06LogY ^ 2))))) + ((q11EdgeS001G022082P06LogK : Rat) * L2.lo))) = N3.frac (747455727119) 1099511627776 := root129_rdn_cert (747455727119 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (750560995966189439671775794676575297023606207754212869258705774728466540122187546555827973577852583263728702364796575102765623604637221457940022034432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((747455727121 : Int)-1) * 750560995966189439671775794676575297023606207754212869258705774728466540122187546555827973577852583263728702364796575102765623604637221457940022034432000000000000000000000 < (510236636717445286539738566204448664070934997865110164160541550396686776736511911330981534224694961756827684285616675166178674576365587169308904163313762477523655935583701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330321813994142685342278777052796411483399038692196426534938097156554424045235730922260986754995882325918681610781870773564197935827658480706087689225551280199287204478975 rfl
  have hInt119 : (510236636717445286539738566204448664070934997865110164160541550396686776736511911330981534224694961756827684285616675166178674576365587169308904163313762477523655935583701 : Int) * 1099511627776 ≤ (747455727121 : Int) * 750560995966189439671775794676575297023606207754212869258705774728466540122187546555827973577852583263728702364796575102765623604637221457940022034432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 420239181972046754329497017623778885540207169062016442723767677571912116076951815633566986822856700937810020754014704329201425668809562977233934345206448719800712795521024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P06LogY) * q11EdgeS001G022082P06LogP6) / ((1 : Rat) - (q11EdgeS001G022082P06LogY ^ 2))))) + ((q11EdgeS001G022082P06LogUp - q11EdgeS001G022082P06LogDown) / q11EdgeS001G022082P06LogDown)) + ((q11EdgeS001G022082P06LogK : Rat) * L2.hi))) = N3.frac (747455727121) 1099511627776 := root129_rup_cert (747455727121 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G022082P06LogPositive.lo = N3.frac (747455727119) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G022082P06LogPositive.hi = N3.frac (747455727121) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (747455727119 : Int) * 1099511627776 = (747455727119 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P06LogY) * q11EdgeS001G022082P06LogP6) / ((1 : Rat) - (q11EdgeS001G022082P06LogY ^ 2))))) + ((q11EdgeS001G022082P06LogK : Rat) * L2.lo))) = q11EdgeS001G022082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (747455727121 : Int) * 1099511627776 = (747455727121 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G022082P06LogY * q11EdgeS001G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P06LogY) * q11EdgeS001G022082P06LogP6) / ((1 : Rat) - (q11EdgeS001G022082P06LogY ^ 2))))) + ((q11EdgeS001G022082P06LogUp - q11EdgeS001G022082P06LogDown) / q11EdgeS001G022082P06LogDown)) + ((q11EdgeS001G022082P06LogK : Rat) * L2.hi))) = q11EdgeS001G022082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G022082P06LogValue : QI := ⟨((747455727119 : Rat) / 1099511627776), ((747455727121 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082P06LogValue_exact : logI q11EdgeS001G022082P06LogArgument = q11EdgeS001G022082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082P06LogArgument q11EdgeS001G022082P06LogK q11EdgeS001G022082P06LogPositive q11EdgeS001G022082P06LogValue q11EdgeS001G022082P06LogK_exact q11EdgeS001G022082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P06LogArgument = N3.frac (193612422175055737649363161485426103181761) (98106273373292528301859394396694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt7 : (0 : Int) * 98106273373292528301859394396694025000000 < (193612422175055737649363161485426103181761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193612422175055737649363161485426103181760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P06LogPositive.lo = N3.frac (747455727119) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G022082P06LogPositive.hi = N3.frac (747455727121) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G022082P06LogValue.lo = N3.frac (747455727119) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G022082P06LogValue.hi = N3.frac (747455727121) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747455727119 : Int) * 1099511627776 = (747455727119 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G022082P06LogPositive.lo = q11EdgeS001G022082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (747455727121 : Int) * 1099511627776 = (747455727121 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G022082P06LogPositive.hi = q11EdgeS001G022082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082P06AtanMagnitude : Rat := ((438672764914560339681 : Rat) / 34331144712500000000)
def q11EdgeS001G022082P06AtanReduced : Rat := ((34331144712500000000 : Rat) / 438672764914560339681)
def q11EdgeS001G022082P06AtanRatio : Rat := ((34331144712500000000 : Rat) / 438672764914560339681)
def q11EdgeS001G022082P06AtanDown : Rat := ((21512329819 : Rat) / 274877906944)
def q11EdgeS001G022082P06AtanUp : Rat := ((86049319277 : Rat) / 1099511627776)
def q11EdgeS001G022082P06AtanIndex : Nat := 0
theorem q11EdgeS001G022082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082P06AtanArgument = q11EdgeS001G022082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082P06AtanArgument = N3.frac (438672764914560339681) (34331144712500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (0 : Int) * 34331144712500000000 ≤ (438672764914560339681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438672764914560339681 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082P06AtanMagnitude = N3.frac (438672764914560339681) (34331144712500000000) := rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (438672764914560339681 : Int) * 34331144712500000000 = (438672764914560339681 : Int) * 34331144712500000000 := rfl
  have hBridge11 : q11EdgeS001G022082P06AtanArgument = q11EdgeS001G022082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082P06AtanMagnitude = q11EdgeS001G022082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G022082P06AtanMagnitude = N3.frac (438672764914560339681) (34331144712500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (1 : Int) * 34331144712500000000 < (438672764914560339681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404341620202060339680 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (438672764914560339681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (438672764914560339681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34331144712500000000 * (438672764914560339681 : Int) = (34331144712500000000 : Int) * 1 * (438672764914560339681 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082P06AtanMagnitude) = N3.frac (34331144712500000000) (438672764914560339681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082P06AtanReduced = N3.frac (34331144712500000000) (438672764914560339681) := rfl
  have hInt14 : (438672764914560339681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (438672764914560339681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34331144712500000000 : Int) * 438672764914560339681 = (34331144712500000000 : Int) * 438672764914560339681 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082P06AtanMagnitude) = q11EdgeS001G022082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082P06AtanIndex_exact : atIdx q11EdgeS001G022082P06AtanReduced = q11EdgeS001G022082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G022082P06AtanReduced = N3.frac (34331144712500000000) (438672764914560339681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (438672764914560339681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438672764914560339680 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34331144712500000000 : Int) * 8 < (1 : Int) * 438672764914560339681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164023607214560339680 rfl
  have hBridge13 : q11EdgeS001G022082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082P06AtanIndex]
theorem q11EdgeS001G022082P06AtanRatio_exact : (q11EdgeS001G022082P06AtanReduced - (q11EdgeS001G022082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082P06AtanReduced * ((q11EdgeS001G022082P06AtanIndex : Rat) / 4)) = q11EdgeS001G022082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G022082P06AtanReduced = N3.frac (34331144712500000000) (438672764914560339681) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (438672764914560339681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (438672764914560339681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34331144712500000000 : Int) * 1 - (0 : Int) * 438672764914560339681) * (438672764914560339681 : Int) = (34331144712500000000 : Int) * 438672764914560339681 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082P06AtanReduced - ((q11EdgeS001G022082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (34331144712500000000) (438672764914560339681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (438672764914560339681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34331144712500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 438672764914560339681 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082P06AtanReduced * ((q11EdgeS001G022082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082P06AtanReduced * ((q11EdgeS001G022082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (438672764914560339681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (438672764914560339681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34331144712500000000 : Int) * 1 * (438672764914560339681 : Int) = (34331144712500000000 : Int) * 438672764914560339681 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P06AtanReduced - ((q11EdgeS001G022082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P06AtanReduced * ((q11EdgeS001G022082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34331144712500000000) (438672764914560339681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082P06AtanRatio = N3.frac (34331144712500000000) (438672764914560339681) := rfl
  have hInt35 : (438672764914560339681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (438672764914560339681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34331144712500000000 : Int) * 438672764914560339681 = (34331144712500000000 : Int) * 438672764914560339681 := rfl
  have hBridge38 : ((q11EdgeS001G022082P06AtanReduced - ((q11EdgeS001G022082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P06AtanReduced * ((q11EdgeS001G022082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082P06AtanDown_exact : rdn q11EdgeS001G022082P06AtanRatio = q11EdgeS001G022082P06AtanDown := by
  have hBridge1 : q11EdgeS001G022082P06AtanRatio = N3.frac (34331144712500000000) (438672764914560339681) := rfl
  have hInt2 : 0 < (438672764914560339681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86049319276 : Int) * 438672764914560339681 ≤ (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 435597004022619009044 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 < ((86049319276 : Int)+1) * 438672764914560339681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3075760891941330636 rfl
  have hBridge5 : (rdn q11EdgeS001G022082P06AtanRatio) = N3.frac (86049319276) 1099511627776 := root129_rdn_cert (86049319276 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86049319276 : Int) * 274877906944 = (21512329819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082P06AtanRatio) = q11EdgeS001G022082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082P06AtanUp_exact : rup q11EdgeS001G022082P06AtanRatio = q11EdgeS001G022082P06AtanUp := by
  have hBridge1 : q11EdgeS001G022082P06AtanRatio = N3.frac (34331144712500000000) (438672764914560339681) := rfl
  have hInt2 : 0 < (438672764914560339681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86049319277 : Int)-1) * 438672764914560339681 < (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435597004022619009043 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 ≤ (86049319277 : Int) * 438672764914560339681 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3075760891941330637 rfl
  have hBridge5 : (rup q11EdgeS001G022082P06AtanRatio) = N3.frac (86049319277) 1099511627776 := root129_rup_cert (86049319277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P06AtanUp = N3.frac (86049319277) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86049319277 : Int) * 1099511627776 = (86049319277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082P06AtanRatio) = q11EdgeS001G022082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082P06AtanH0 : Rat := ((8515639609577219748144123689804093982675342742861148079304542395574736303373652246408618646679697171015801988508901853 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G022082P06AtanH1 : Rat := ((37506687396107394236250253811707641749148362164839171561284889564275859129911273577776491663067 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G022082P06AtanH2 : Rat := ((297630293170689919718238225531521819433020579588264814946119664578556333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G022082P06AtanH3 : Rat := ((562511143352656170594731187639357748131729843535 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G022082P06AtanH4 : Rat := ((826971477976884628455647 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G022082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P06AtanP1 : Rat := ((462780334241436572761 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G022082P06AtanP2 : Rat := ((214165637760615751622593383014577647163121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G022082P06AtanP3 : Rat := ((99111645425888187165661681754467141552799506495397048552347081 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G022082P06AtanP4 : Rat := ((45866920397411283495509312547006672747451866409271180164890220253498449739182460641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G022082P06AtanP5 : Rat := ((21226308752139358575273071544320071269802939163348575774949324297108434878592166347638661725205815199801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G022082P06AtanP6 : Rat := ((9823118259026982813493981551557124618497399823600617438998822010784431224078738011615827756140040749060503102721073889220561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G022082P06AtanH6_exact : hsum (-q11EdgeS001G022082P06AtanDown ^ 2) 6 0 = q11EdgeS001G022082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21512329819 : Int) * (21512329819 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06AtanDown ^ 2) = (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) := pow_two q11EdgeS001G022082P06AtanDown
  have hBridge8 : (q11EdgeS001G022082P06AtanDown ^ 2) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P06AtanDown ^ 2)) = N3.frac (-462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082P06AtanH5_exact : hsum (-q11EdgeS001G022082P06AtanDown ^ 2) 5 1 = q11EdgeS001G022082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21512329819 : Int) * (21512329819 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06AtanDown ^ 2) = (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) := pow_two q11EdgeS001G022082P06AtanDown
  have hBridge8 : (q11EdgeS001G022082P06AtanDown ^ 2) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P06AtanDown ^ 2)) = N3.frac (-462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-462780334241436572761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH6)) = q11EdgeS001G022082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P06AtanDown ^ 2) 5 0 q11EdgeS001G022082P06AtanH6 q11EdgeS001G022082P06AtanH5 q11EdgeS001G022082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8bd8c7b47df98937 : q11EdgeS001G022082P06AtanH4 = N3.frac (826971477976884628455647) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanH4_exact : hsum (-q11EdgeS001G022082P06AtanDown ^ 2) 4 2 = q11EdgeS001G022082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21512329819 : Int) * (21512329819 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06AtanDown ^ 2) = (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) := pow_two q11EdgeS001G022082P06AtanDown
  have hBridge8 : (q11EdgeS001G022082P06AtanDown ^ 2) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P06AtanDown ^ 2)) = N3.frac (-462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P06AtanH4 = N3.frac (826971477976884628455647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8bd8c7b47df98937
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-462780334241436572761 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-462780334241436572761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH5) = N3.frac (-462780334241436572761) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-462780334241436572761 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826971477976884628455647 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH5)) = N3.frac (826971477976884628455647) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826971477976884628455647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826971477976884628455647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH5)) = q11EdgeS001G022082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P06AtanDown ^ 2) 4 1 q11EdgeS001G022082P06AtanH5 q11EdgeS001G022082P06AtanH4 q11EdgeS001G022082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_92981fe6285765ea : q11EdgeS001G022082P06AtanH3 = N3.frac (562511143352656170594731187639357748131729843535) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanH3_exact : hsum (-q11EdgeS001G022082P06AtanDown ^ 2) 3 3 = q11EdgeS001G022082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21512329819 : Int) * (21512329819 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06AtanDown ^ 2) = (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) := pow_two q11EdgeS001G022082P06AtanDown
  have hBridge8 : (q11EdgeS001G022082P06AtanDown ^ 2) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P06AtanDown ^ 2)) = N3.frac (-462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P06AtanH3 = N3.frac (562511143352656170594731187639357748131729843535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_92981fe6285765ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P06AtanH4 = N3.frac (826971477976884628455647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8bd8c7b47df98937
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-462780334241436572761 : Int) * (826971477976884628455647 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-382706136986277472050008037520332267976831367 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH4) = N3.frac (-382706136986277472050008037520332267976831367) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-382706136986277472050008037520332267976831367 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562511143352656170594731187639357748131729843535 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH4)) = N3.frac (562511143352656170594731187639357748131729843535) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562511143352656170594731187639357748131729843535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562511143352656170594731187639357748131729843535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH4)) = q11EdgeS001G022082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P06AtanDown ^ 2) 3 2 q11EdgeS001G022082P06AtanH4 q11EdgeS001G022082P06AtanH3 q11EdgeS001G022082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b50497acefac686c : q11EdgeS001G022082P06AtanH2 = N3.frac (297630293170689919718238225531521819433020579588264814946119664578556333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanH2_exact : hsum (-q11EdgeS001G022082P06AtanDown ^ 2) 2 4 = q11EdgeS001G022082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21512329819 : Int) * (21512329819 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06AtanDown ^ 2) = (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) := pow_two q11EdgeS001G022082P06AtanDown
  have hBridge8 : (q11EdgeS001G022082P06AtanDown ^ 2) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P06AtanDown ^ 2)) = N3.frac (-462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P06AtanH2 = N3.frac (297630293170689919718238225531521819433020579588264814946119664578556333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b50497acefac686c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P06AtanH3 = N3.frac (562511143352656170594731187639357748131729843535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_92981fe6285765ea
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-462780334241436572761 : Int) * (562511143352656170594731187639357748131729843535 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-260319094935274865005927550670369095253615553773010544871433172950135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH3) = N3.frac (-260319094935274865005927550670369095253615553773010544871433172950135) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-260319094935274865005927550670369095253615553773010544871433172950135 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297630293170689919718238225531521819433020579588264814946119664578556333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH3)) = N3.frac (297630293170689919718238225531521819433020579588264814946119664578556333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297630293170689919718238225531521819433020579588264814946119664578556333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297630293170689919718238225531521819433020579588264814946119664578556333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH3)) = q11EdgeS001G022082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P06AtanDown ^ 2) 2 3 q11EdgeS001G022082P06AtanH3 q11EdgeS001G022082P06AtanH2 q11EdgeS001G022082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_86c9da16bf13aeea : q11EdgeS001G022082P06AtanH1 = N3.frac (37506687396107394236250253811707641749148362164839171561284889564275859129911273577776491663067) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanH1_exact : hsum (-q11EdgeS001G022082P06AtanDown ^ 2) 1 5 = q11EdgeS001G022082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21512329819 : Int) * (21512329819 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06AtanDown ^ 2) = (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) := pow_two q11EdgeS001G022082P06AtanDown
  have hBridge8 : (q11EdgeS001G022082P06AtanDown ^ 2) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P06AtanDown ^ 2)) = N3.frac (-462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P06AtanH1 = N3.frac (37506687396107394236250253811707641749148362164839171561284889564275859129911273577776491663067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_86c9da16bf13aeea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P06AtanH2 = N3.frac (297630293170689919718238225531521819433020579588264814946119664578556333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b50497acefac686c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-462780334241436572761 : Int) * (297630293170689919718238225531521819433020579588264814946119664578556333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-137737446553908637990622510097666667082773750107330350470985939793107289715188752492691845413 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH2) = N3.frac (-137737446553908637990622510097666667082773750107330350470985939793107289715188752492691845413) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-137737446553908637990622510097666667082773750107330350470985939793107289715188752492691845413 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37506687396107394236250253811707641749148362164839171561284889564275859129911273577776491663067 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH2)) = N3.frac (37506687396107394236250253811707641749148362164839171561284889564275859129911273577776491663067) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37506687396107394236250253811707641749148362164839171561284889564275859129911273577776491663067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37506687396107394236250253811707641749148362164839171561284889564275859129911273577776491663067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH2)) = q11EdgeS001G022082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P06AtanDown ^ 2) 1 4 q11EdgeS001G022082P06AtanH2 q11EdgeS001G022082P06AtanH1 q11EdgeS001G022082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_24badab197b2a2dd : q11EdgeS001G022082P06AtanH0 = N3.frac (8515639609577219748144123689804093982675342742861148079304542395574736303373652246408618646679697171015801988508901853) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanH0_exact : hsum (-q11EdgeS001G022082P06AtanDown ^ 2) 0 6 = q11EdgeS001G022082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21512329819 : Int) * (21512329819 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P06AtanDown ^ 2) = (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) := pow_two q11EdgeS001G022082P06AtanDown
  have hBridge8 : (q11EdgeS001G022082P06AtanDown ^ 2) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P06AtanDown ^ 2)) = N3.frac (-462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P06AtanH0 = N3.frac (8515639609577219748144123689804093982675342742861148079304542395574736303373652246408618646679697171015801988508901853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_24badab197b2a2dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P06AtanH1 = N3.frac (37506687396107394236250253811707641749148362164839171561284889564275859129911273577776491663067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_86c9da16bf13aeea
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-462780334241436572761 : Int) * (37506687396107394236250253811707641749148362164839171561284889564275859129911273577776491663067 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-17357357329459656265055931883257381987238292899025214723009894782227817766212426625783389143817372446383385641917987 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH1) = N3.frac (-17357357329459656265055931883257381987238292899025214723009894782227817766212426625783389143817372446383385641917987) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-17357357329459656265055931883257381987238292899025214723009894782227817766212426625783389143817372446383385641917987 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8515639609577219748144123689804093982675342742861148079304542395574736303373652246408618646679697171015801988508901853 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH1)) = N3.frac (8515639609577219748144123689804093982675342742861148079304542395574736303373652246408618646679697171015801988508901853) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8515639609577219748144123689804093982675342742861148079304542395574736303373652246408618646679697171015801988508901853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8515639609577219748144123689804093982675342742861148079304542395574736303373652246408618646679697171015801988508901853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P06AtanDown ^ 2)) * q11EdgeS001G022082P06AtanH1)) = q11EdgeS001G022082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P06AtanDown ^ 2) 0 5 q11EdgeS001G022082P06AtanH1 q11EdgeS001G022082P06AtanH0 q11EdgeS001G022082P06AtanH1_exact hBridge33
theorem q11EdgeS001G022082P06AtanP0_exact : (q11EdgeS001G022082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G022082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_276998ab4aed1a63 : q11EdgeS001G022082P06AtanP1 = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanP1_exact : (q11EdgeS001G022082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G022082P06AtanP1 = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_276998ab4aed1a63
  have hBridge2 : q11EdgeS001G022082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21512329819 : Int) * (21512329819 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P06AtanDown ^ 2) = (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) := pow_two q11EdgeS001G022082P06AtanDown
  have hBridge10 : (q11EdgeS001G022082P06AtanDown ^ 2) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (462780334241436572761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P06AtanP0 * (q11EdgeS001G022082P06AtanDown ^ 2)) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (462780334241436572761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (462780334241436572761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P06AtanP0 * (q11EdgeS001G022082P06AtanDown ^ 2)) = q11EdgeS001G022082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P06AtanDown ^ 2) 0 q11EdgeS001G022082P06AtanP0 q11EdgeS001G022082P06AtanP1 q11EdgeS001G022082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1d698ddabbfcec44 : q11EdgeS001G022082P06AtanP2 = N3.frac (214165637760615751622593383014577647163121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanP2_exact : (q11EdgeS001G022082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G022082P06AtanP2 = N3.frac (214165637760615751622593383014577647163121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1d698ddabbfcec44
  have hBridge2 : q11EdgeS001G022082P06AtanP1 = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_276998ab4aed1a63
  have hBridge3 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21512329819 : Int) * (21512329819 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P06AtanDown ^ 2) = (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) := pow_two q11EdgeS001G022082P06AtanDown
  have hBridge10 : (q11EdgeS001G022082P06AtanDown ^ 2) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (462780334241436572761 : Int) * (462780334241436572761 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (214165637760615751622593383014577647163121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P06AtanP1 * (q11EdgeS001G022082P06AtanDown ^ 2)) = N3.frac (214165637760615751622593383014577647163121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214165637760615751622593383014577647163121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (214165637760615751622593383014577647163121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P06AtanP1 * (q11EdgeS001G022082P06AtanDown ^ 2)) = q11EdgeS001G022082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P06AtanDown ^ 2) 1 q11EdgeS001G022082P06AtanP1 q11EdgeS001G022082P06AtanP2 q11EdgeS001G022082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_170257fa98cf73a2 : q11EdgeS001G022082P06AtanP3 = N3.frac (99111645425888187165661681754467141552799506495397048552347081) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanP3_exact : (q11EdgeS001G022082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G022082P06AtanP3 = N3.frac (99111645425888187165661681754467141552799506495397048552347081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_170257fa98cf73a2
  have hBridge2 : q11EdgeS001G022082P06AtanP2 = N3.frac (214165637760615751622593383014577647163121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1d698ddabbfcec44
  have hBridge3 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21512329819 : Int) * (21512329819 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P06AtanDown ^ 2) = (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) := pow_two q11EdgeS001G022082P06AtanDown
  have hBridge10 : (q11EdgeS001G022082P06AtanDown ^ 2) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214165637760615751622593383014577647163121 : Int) * (462780334241436572761 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (99111645425888187165661681754467141552799506495397048552347081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P06AtanP2 * (q11EdgeS001G022082P06AtanDown ^ 2)) = N3.frac (99111645425888187165661681754467141552799506495397048552347081) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99111645425888187165661681754467141552799506495397048552347081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (99111645425888187165661681754467141552799506495397048552347081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P06AtanP2 * (q11EdgeS001G022082P06AtanDown ^ 2)) = q11EdgeS001G022082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P06AtanDown ^ 2) 2 q11EdgeS001G022082P06AtanP2 q11EdgeS001G022082P06AtanP3 q11EdgeS001G022082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_869a0bba3b277fe4 : q11EdgeS001G022082P06AtanP4 = N3.frac (45866920397411283495509312547006672747451866409271180164890220253498449739182460641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanP4_exact : (q11EdgeS001G022082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G022082P06AtanP4 = N3.frac (45866920397411283495509312547006672747451866409271180164890220253498449739182460641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_869a0bba3b277fe4
  have hBridge2 : q11EdgeS001G022082P06AtanP3 = N3.frac (99111645425888187165661681754467141552799506495397048552347081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_170257fa98cf73a2
  have hBridge3 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21512329819 : Int) * (21512329819 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P06AtanDown ^ 2) = (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) := pow_two q11EdgeS001G022082P06AtanDown
  have hBridge10 : (q11EdgeS001G022082P06AtanDown ^ 2) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99111645425888187165661681754467141552799506495397048552347081 : Int) * (462780334241436572761 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (45866920397411283495509312547006672747451866409271180164890220253498449739182460641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P06AtanP3 * (q11EdgeS001G022082P06AtanDown ^ 2)) = N3.frac (45866920397411283495509312547006672747451866409271180164890220253498449739182460641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45866920397411283495509312547006672747451866409271180164890220253498449739182460641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (45866920397411283495509312547006672747451866409271180164890220253498449739182460641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P06AtanP3 * (q11EdgeS001G022082P06AtanDown ^ 2)) = q11EdgeS001G022082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P06AtanDown ^ 2) 3 q11EdgeS001G022082P06AtanP3 q11EdgeS001G022082P06AtanP4 q11EdgeS001G022082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4d367bf6a2024944 : q11EdgeS001G022082P06AtanP5 = N3.frac (21226308752139358575273071544320071269802939163348575774949324297108434878592166347638661725205815199801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanP5_exact : (q11EdgeS001G022082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G022082P06AtanP5 = N3.frac (21226308752139358575273071544320071269802939163348575774949324297108434878592166347638661725205815199801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4d367bf6a2024944
  have hBridge2 : q11EdgeS001G022082P06AtanP4 = N3.frac (45866920397411283495509312547006672747451866409271180164890220253498449739182460641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_869a0bba3b277fe4
  have hBridge3 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21512329819 : Int) * (21512329819 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P06AtanDown ^ 2) = (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) := pow_two q11EdgeS001G022082P06AtanDown
  have hBridge10 : (q11EdgeS001G022082P06AtanDown ^ 2) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45866920397411283495509312547006672747451866409271180164890220253498449739182460641 : Int) * (462780334241436572761 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (21226308752139358575273071544320071269802939163348575774949324297108434878592166347638661725205815199801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P06AtanP4 * (q11EdgeS001G022082P06AtanDown ^ 2)) = N3.frac (21226308752139358575273071544320071269802939163348575774949324297108434878592166347638661725205815199801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21226308752139358575273071544320071269802939163348575774949324297108434878592166347638661725205815199801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (21226308752139358575273071544320071269802939163348575774949324297108434878592166347638661725205815199801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P06AtanP4 * (q11EdgeS001G022082P06AtanDown ^ 2)) = q11EdgeS001G022082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P06AtanDown ^ 2) 4 q11EdgeS001G022082P06AtanP4 q11EdgeS001G022082P06AtanP5 q11EdgeS001G022082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_373fb3a690c6860a : q11EdgeS001G022082P06AtanP6 = N3.frac (9823118259026982813493981551557124618497399823600617438998822010784431224078738011615827756140040749060503102721073889220561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanP6_exact : (q11EdgeS001G022082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G022082P06AtanP6 = N3.frac (9823118259026982813493981551557124618497399823600617438998822010784431224078738011615827756140040749060503102721073889220561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_373fb3a690c6860a
  have hBridge2 : q11EdgeS001G022082P06AtanP5 = N3.frac (21226308752139358575273071544320071269802939163348575774949324297108434878592166347638661725205815199801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4d367bf6a2024944
  have hBridge3 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21512329819 : Int) * (21512329819 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (462780334241436572761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P06AtanDown ^ 2) = (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanDown) := pow_two q11EdgeS001G022082P06AtanDown
  have hBridge10 : (q11EdgeS001G022082P06AtanDown ^ 2) = N3.frac (462780334241436572761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21226308752139358575273071544320071269802939163348575774949324297108434878592166347638661725205815199801 : Int) * (462780334241436572761 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (9823118259026982813493981551557124618497399823600617438998822010784431224078738011615827756140040749060503102721073889220561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P06AtanP5 * (q11EdgeS001G022082P06AtanDown ^ 2)) = N3.frac (9823118259026982813493981551557124618497399823600617438998822010784431224078738011615827756140040749060503102721073889220561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9823118259026982813493981551557124618497399823600617438998822010784431224078738011615827756140040749060503102721073889220561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (9823118259026982813493981551557124618497399823600617438998822010784431224078738011615827756140040749060503102721073889220561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P06AtanP5 * (q11EdgeS001G022082P06AtanDown ^ 2)) = q11EdgeS001G022082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P06AtanDown ^ 2) 5 q11EdgeS001G022082P06AtanP5 q11EdgeS001G022082P06AtanP6 q11EdgeS001G022082P06AtanP5_exact hBridge19
def q11EdgeS001G022082P06AtanSeries : QI := ⟨((179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741 : Rat) / (45045 * 2 ^ 494)), ((179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G022082P06AtanShifted : QI := ⟨((179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741 : Rat) / (45045 * 2 ^ 494)), ((179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G022082P06AtanPositive : QI := ⟨((65594187095670682295616367824595374195591143338432702739151059428234749691823043754139160872697966497781979081355467605611371197263194876081811620223707085083380102313 : Rat) / (859165191650390625 * 2 ^ 494)), ((65594187095710676597753066107275861680362466966774078153807295501397434269402413999315646824889281955008123706502331469190535047234403150123456756123667077745582197591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G022082P06AtanValue : QI := ⟨((205154317967 : Rat) / 137438953472), ((820617271869 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_11b87a26891f288f : q11EdgeS001G022082P06AtanSeries.lo = N3.frac (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51a2196f6fd72240 : q11EdgeS001G022082P06AtanSeries.hi = N3.frac (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanSeries_exact : atser q11EdgeS001G022082P06AtanRatio = q11EdgeS001G022082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082P06AtanRatio q11EdgeS001G022082P06AtanDown q11EdgeS001G022082P06AtanUp q11EdgeS001G022082P06AtanH0 q11EdgeS001G022082P06AtanP6 q11EdgeS001G022082P06AtanSeries
    q11EdgeS001G022082P06AtanDown_exact q11EdgeS001G022082P06AtanUp_exact q11EdgeS001G022082P06AtanH0_exact q11EdgeS001G022082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P06AtanDown = N3.frac (21512329819) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G022082P06AtanUp = N3.frac (86049319277) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082P06AtanH0 = N3.frac (8515639609577219748144123689804093982675342742861148079304542395574736303373652246408618646679697171015801988508901853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_24badab197b2a2dd
  have hBridge7 : q11EdgeS001G022082P06AtanP6 = N3.frac (9823118259026982813493981551557124618497399823600617438998822010784431224078738011615827756140040749060503102721073889220561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_373fb3a690c6860a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (21512329819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21512329819 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21512329819 : Int) * (8515639609577219748144123689804093982675342742861148079304542395574736303373652246408618646679697171015801988508901853 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (183191247900965542371116501961796917251785245083297125202997684158472093422126849519352462571567074793933179637599544679236254607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanH0) = N3.frac (183191247900965542371116501961796917251785245083297125202997684158472093422126849519352462571567074793933179637599544679236254607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21512329819 : Int) * (9823118259026982813493981551557124618497399823600617438998822010784431224078738011615827756140040749060503102721073889220561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (211318159839229528304327094908598217812400613199208902479785772248471459402703706531171939810779258945889357131808577866781777068208459 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanP6) = N3.frac (211318159839229528304327094908598217812400613199208902479785772248471459402703706531171939810779258945889357131808577866781777068208459) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (211318159839229528304327094908598217812400613199208902479785772248471459402703706531171939810779258945889357131808577866781777068208459 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (211318159839229528304327094908598217812400613199208902479785772248471459402703706531171939810779258945889357131808577866781777068208459 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanP6) / (13 : Rat)) = N3.frac (211318159839229528304327094908598217812400613199208902479785772248471459402703706531171939810779258945889357131808577866781777068208459) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((183191247900965542371116501961796917251785245083297125202997684158472093422126849519352462571567074793933179637599544679236254607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (211318159839229528304327094908598217812400613199208902479785772248471459402703706531171939810779258945889357131808577866781777068208459 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanH0) - ((q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanP6) / (13 : Rat))) = N3.frac (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((183191247900965542371116501961796917251785245083297125202997684158472093422126849519352462571567074793933179637599544679236254607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (211318159839229528304327094908598217812400613199208902479785772248471459402703706531171939810779258945889357131808577866781777068208459 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (179940011480858188546367603509195719650130770802845613693664668501938083233293755452167089160401643094599734493711194942232584049469520155898778677784611 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanH0) + ((q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanP6) / (13 : Rat))) = N3.frac (179940011480858188546367603509195719650130770802845613693664668501938083233293755452167089160401643094599734493711194942232584049469520155898778677784611) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((86049319277 : Int) * 274877906944 - (21512329819 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G022082P06AtanUp - q11EdgeS001G022082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((179940011480858188546367603509195719650130770802845613693664668501938083233293755452167089160401643094599734493711194942232584049469520155898778677784611 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanH0) + ((q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P06AtanUp - q11EdgeS001G022082P06AtanDown)) = N3.frac (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082P06AtanSeries.lo = N3.frac (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11b87a26891f288f
  have hBridge52 : q11EdgeS001G022082P06AtanSeries.hi = N3.frac (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_51a2196f6fd72240
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanH0) - ((q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanP6) / (13 : Rat))) = q11EdgeS001G022082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanH0) + ((q11EdgeS001G022082P06AtanDown * q11EdgeS001G022082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P06AtanUp - q11EdgeS001G022082P06AtanDown)) = q11EdgeS001G022082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f8a03e9681b0185b : q11EdgeS001G022082P06AtanShifted.lo = N3.frac (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2901b329a43af149 : q11EdgeS001G022082P06AtanShifted.hi = N3.frac (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanShifted_exact : atanS q11EdgeS001G022082P06AtanReduced = q11EdgeS001G022082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082P06AtanReduced q11EdgeS001G022082P06AtanRatio q11EdgeS001G022082P06AtanIndex q11EdgeS001G022082P06AtanSeries q11EdgeS001G022082P06AtanShifted
    q11EdgeS001G022082P06AtanIndex_exact q11EdgeS001G022082P06AtanRatio_exact q11EdgeS001G022082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P06AtanSeries.lo = N3.frac (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11b87a26891f288f
  have hBridge5 : q11EdgeS001G022082P06AtanSeries.hi = N3.frac (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_51a2196f6fd72240
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082P06AtanSeries.lo) = N3.frac (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082P06AtanSeries.hi) = N3.frac (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082P06AtanShifted.lo = N3.frac (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8a03e9681b0185b
  have hBridge17 : q11EdgeS001G022082P06AtanShifted.hi = N3.frac (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2901b329a43af149
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082P06AtanSeries.lo) = q11EdgeS001G022082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082P06AtanSeries.hi) = q11EdgeS001G022082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d5c099c3d09787ec : q11EdgeS001G022082P06AtanPositive.lo = N3.frac (65594187095670682295616367824595374195591143338432702739151059428234749691823043754139160872697966497781979081355467605611371197263194876081811620223707085083380102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f245f0179cc1f1aa : q11EdgeS001G022082P06AtanPositive.hi = N3.frac (65594187095710676597753066107275861680362466966774078153807295501397434269402413999315646824889281955008123706502331469190535047234403150123456756123667077745582197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G022082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P06AtanPositive_exact : atanP q11EdgeS001G022082P06AtanMagnitude = q11EdgeS001G022082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082P06AtanMagnitude q11EdgeS001G022082P06AtanReduced q11EdgeS001G022082P06AtanShifted q11EdgeS001G022082P06AtanPositive
    q11EdgeS001G022082P06AtanReduced_exact q11EdgeS001G022082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P06AtanMagnitude = N3.frac (438672764914560339681) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (1 : Int) * 34331144712500000000 < (438672764914560339681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404341620202060339680 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082P06AtanShifted.lo = N3.frac (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8a03e9681b0185b
  have hBridge24 : q11EdgeS001G022082P06AtanShifted.hi = N3.frac (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2901b329a43af149
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (179940011482953577367864922701822554269414941314843039299562923991562385698707636843083441765600252750881429201595006000520856688510548388241879297273891 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65594187095670682295616367824595374195591143338432702739151059428234749691823043754139160872697966497781979081355467605611371197263194876081811620223707085083380102313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P06AtanShifted.hi) = N3.frac (65594187095670682295616367824595374195591143338432702739151059428234749691823043754139160872697966497781979081355467605611371197263194876081811620223707085083380102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (179940011480856724111519917648564570663363054217196173757415197984243898317892073544953428423715382073056845793446699928987660616024903358183695993163741 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65594187095710676597753066107275861680362466966774078153807295501397434269402413999315646824889281955008123706502331469190535047234403150123456756123667077745582197591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P06AtanShifted.lo) = N3.frac (65594187095710676597753066107275861680362466966774078153807295501397434269402413999315646824889281955008123706502331469190535047234403150123456756123667077745582197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082P06AtanPositive.lo = N3.frac (65594187095670682295616367824595374195591143338432702739151059428234749691823043754139160872697966497781979081355467605611371197263194876081811620223707085083380102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5c099c3d09787ec
  have hBridge46 : q11EdgeS001G022082P06AtanPositive.hi = N3.frac (65594187095710676597753066107275861680362466966774078153807295501397434269402413999315646824889281955008123706502331469190535047234403150123456756123667077745582197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f245f0179cc1f1aa
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65594187095670682295616367824595374195591143338432702739151059428234749691823043754139160872697966497781979081355467605611371197263194876081811620223707085083380102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65594187095670682295616367824595374195591143338432702739151059428234749691823043754139160872697966497781979081355467605611371197263194876081811620223707085083380102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P06AtanShifted.hi) = q11EdgeS001G022082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65594187095710676597753066107275861680362466966774078153807295501397434269402413999315646824889281955008123706502331469190535047234403150123456756123667077745582197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65594187095710676597753066107275861680362466966774078153807295501397434269402413999315646824889281955008123706502331469190535047234403150123456756123667077745582197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P06AtanShifted.lo) = q11EdgeS001G022082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082P06AtanValue_exact : atanI q11EdgeS001G022082P06AtanArgument = q11EdgeS001G022082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082P06AtanArgument q11EdgeS001G022082P06AtanMagnitude q11EdgeS001G022082P06AtanPositive q11EdgeS001G022082P06AtanValue
    q11EdgeS001G022082P06AtanMagnitude_exact q11EdgeS001G022082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P06AtanArgument = N3.frac (438672764914560339681) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (0 : Int) * 34331144712500000000 ≤ (438672764914560339681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438672764914560339681 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P06AtanPositive.lo = N3.frac (65594187095670682295616367824595374195591143338432702739151059428234749691823043754139160872697966497781979081355467605611371197263194876081811620223707085083380102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5c099c3d09787ec
  have hBridge10 : q11EdgeS001G022082P06AtanPositive.hi = N3.frac (65594187095710676597753066107275861680362466966774078153807295501397434269402413999315646824889281955008123706502331469190535047234403150123456756123667077745582197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f245f0179cc1f1aa
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1641234543736 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65594187095670682295616367824595374195591143338432702739151059428234749691823043754139160872697966497781979081355467605611371197263194876081811620223707085083380102313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38412578609747485500083482195155643195589371751379252967584555256637784170455140630919029433394905952762600724949719751574119180469271133885332663451384978296052645888 rfl
  have hInt13 : (65594187095670682295616367824595374195591143338432702739151059428234749691823043754139160872697966497781979081355467605611371197263194876081811620223707085083380102313 : Int) * 1099511627776 < ((1641234543736 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5530909968059973894474032559854724380174879291228129998181296382838737696774966356055716945509780247516900560163955663527585214678710369746492642148615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G022082P06AtanPositive.lo) = N3.frac (1641234543736) 1099511627776 := root129_rdn_cert (1641234543736 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1641234543738 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65594187095710676597753066107275861680362466966774078153807295501397434269402413999315646824889281955008123706502331469190535047234403150123456756123667077745582197591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38443290276026309761732550334259329343541249888156962274252251973505594414203315337414855599918198292504729145234890455330674910370019416571253583146226466087675887615 rfl
  have hInt17 : (65594187095710676597753066107275861680362466966774078153807295501397434269402413999315646824889281955008123706502331469190535047234403150123456756123667077745582197591 : Int) * 1099511627776 ≤ (1641234543738 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5500198301781149632824964420751038232223001154450420691513599665970927453026791649559890778986487907774772139878784959771029484777962087060571722453773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G022082P06AtanPositive.hi) = N3.frac (1641234543738) 1099511627776 := root129_rup_cert (1641234543738 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082P06AtanValue.lo = N3.frac (205154317967) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G022082P06AtanValue.hi = N3.frac (820617271869) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1641234543736 : Int) * 137438953472 = (205154317967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082P06AtanPositive.lo) = q11EdgeS001G022082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1641234543738 : Int) * 549755813888 = (820617271869 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082P06AtanPositive.hi) = q11EdgeS001G022082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082P06 : EV := ⟨⟨((-836590163603 : Rat) / 1099511627776), ((-836590163601 : Rat) / 1099511627776)⟩, ⟨((747455727119 : Rat) / 2199023255552), ((747455727121 : Rat) / 2199023255552)⟩, ⟨((205154317967 : Rat) / 137438953472), ((820617271869 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G022082P06AtU_exact : edge q11EdgeS001G022082P06U q11EdgeS001G022082Y = q11EdgeS001G022082P06 := by
  refine q11Edge082_exact q11EdgeS001G022082P06U q11EdgeS001G022082Y q11EdgeS001G022082P06LogArgument q11EdgeS001G022082P06AtanArgument q11EdgeS001G022082P06LogValue q11EdgeS001G022082P06AtanValue q11EdgeS001G022082P06
    q11EdgeS001G022082P06LogArgument_exact q11EdgeS001G022082P06AtanArgument_exact q11EdgeS001G022082P06LogValue_exact q11EdgeS001G022082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P06U = N3.frac (438672764914560339681) (313219209776942845000) := rfl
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
  have hInt17 : 0 < (313219209776942845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313219209776942844999 rfl
  have hInt18 : (0 : Int) * 313219209776942845000 ≤ (438672764914560339681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438672764914560339681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082P06LogValue.lo = N3.frac (747455727119) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G022082P06LogValue.hi = N3.frac (747455727121) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747455727119 : Int) * (2199023255552 : Int) = (747455727119 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.lo) = N3.frac (747455727119) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (747455727121 : Int) * (2199023255552 : Int) = (747455727121 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.hi) = N3.frac (747455727121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082P06AtanValue.lo = N3.frac (205154317967) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G022082P06AtanValue.hi = N3.frac (820617271869) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747455727119 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451567528433 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1451567528433) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (438672764914560339681 : Int) * (-1451567528433 : Int) * (688776326385117682757732925440000 : Int) = (-636763141157898790685594105649873 : Int) * 313219209776942845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.lo) - (1 : Rat))) = N3.frac (-636763141157898790685594105649873) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269053252494186594827239424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (205154317967 : Int) * (269053252494186594827239424 : Int) = (44019891115745723746796875 : Int) * 62643841955388569 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082P06AtanValue.lo) = N3.frac (44019891115745723746796875) (269053252494186594827239424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269053252494186594827239424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-636763141157898790685594105649873 : Int) * 269053252494186594827239424 + (44019891115745723746796875 : Int) * 688776326385117682757732925440000) * (688776326385117682757732925440000 : Int) = (-524072219901589737893794105649873 : Int) * 688776326385117682757732925440000 * 269053252494186594827239424 := rfl
  have hBridge57 : ((q11EdgeS001G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P06AtanValue.lo)) = N3.frac (-524072219901589737893794105649873) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((747455727121 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451567528431 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1451567528431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (438672764914560339681 : Int) * (-1451567528431 : Int) * (688776326385117682757732925440000 : Int) = (-636763141157021445155764984970511 : Int) * 313219209776942845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.hi) - (1 : Rat))) = N3.frac (-636763141157021445155764984970511) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076213009976746379308957696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (820617271869 : Int) * (1076213009976746379308957696 : Int) = (176079564463197464641640625 : Int) * 62643841955388569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082P06AtanValue.hi) = N3.frac (176079564463197464641640625) (1076213009976746379308957696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076213009976746379308957696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-636763141157021445155764984970511 : Int) * 1076213009976746379308957696 + (176079564463197464641640625 : Int) * 688776326385117682757732925440000) * (688776326385117682757732925440000 : Int) = (-524072219900575067785114984970511 : Int) * 688776326385117682757732925440000 * 1076213009976746379308957696 := rfl
  have hBridge77 : ((q11EdgeS001G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P06AtanValue.hi)) = N3.frac (-524072219900575067785114984970511) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688776326385117682757732925440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-836590163603 : Int) * 688776326385117682757732925440000 ≤ (-524072219901589737893794105649873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220172560957293395543420202647552 rfl
  have hInt80 : (-524072219901589737893794105649873 : Int) * 1099511627776 < ((-836590163603 : Int)+1) * 688776326385117682757732925440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468603765427824287214312722792447 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P06AtanValue.lo))) = N3.frac (-836590163603) 1099511627776 := root129_rdn_cert (-836590163603 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688776326385117682757732925440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-836590163601 : Int)-1) * 688776326385117682757732925440000 < (-524072219900575067785114984970511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647037817421606516215342866366463 rfl
  have hInt84 : (-524072219900575067785114984970511 : Int) * 1099511627776 ≤ (-836590163601 : Int) * 688776326385117682757732925440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41738508963511166542390059073536 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P06AtanValue.hi))) = N3.frac (-836590163601) 1099511627776 := root129_rup_cert (-836590163601 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082P06.g.lo = N3.frac (-836590163603) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-836590163603 : Int) * 1099511627776 = (-836590163603 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P06AtanValue.lo))) = q11EdgeS001G022082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082P06.g.hi = N3.frac (-836590163601) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-836590163601 : Int) * 1099511627776 = (-836590163601 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P06AtanValue.hi))) = q11EdgeS001G022082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082P06.l.lo = N3.frac (747455727119) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747455727119 : Int) * 2199023255552 = (747455727119 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.lo) = q11EdgeS001G022082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082P06.l.hi = N3.frac (747455727121) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (747455727121 : Int) * 2199023255552 = (747455727121 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P06LogValue.hi) = q11EdgeS001G022082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082P06.a.lo = N3.frac (205154317967) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (205154317967 : Int) * 137438953472 = (205154317967 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G022082P06AtanValue.lo = q11EdgeS001G022082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082P06.a.hi = N3.frac (820617271869) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (820617271869 : Int) * 549755813888 = (820617271869 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G022082P06AtanValue.hi = q11EdgeS001G022082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082P06_exact : edge (q11EdgeS001G022082X - pinnedEdge 6) q11EdgeS001G022082Y = q11EdgeS001G022082P06 := by
  rw [q11EdgeS001G022082P06U_exact]
  exact q11EdgeS001G022082P06AtU_exact

end Li2Lean.P0.Q11Data
end
