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
def q11EdgeS001G022082P05U : Rat := ((238912583068339097653 : Rat) / 156609604888471422500)
def q11EdgeS001G022082P05LogArgument : Rat := ((57373879222703683861919230166026270108409 : Rat) / 24526568343323132075464848599173506250000)
def q11EdgeS001G022082P05AtanArgument : Rat := ((238912583068339097653 : Rat) / 17165572356250000000)
theorem q11EdgeS001G022082P05U_exact : q11EdgeS001G022082X - pinnedEdge 5 = q11EdgeS001G022082P05U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 32 - (28 : Int) * 313219209776942845000) * (156609604888471422500 : Int) = (238912583068339097653 : Int) * 313219209776942845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G022082X - pinnedEdge 5) = N3.frac (238912583068339097653) (156609604888471422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082P05U = N3.frac (238912583068339097653) (156609604888471422500) := rfl
  have hInt9 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (238912583068339097653 : Int) * 156609604888471422500 = (238912583068339097653 : Int) * 156609604888471422500 := rfl
  have hBridge12 : (q11EdgeS001G022082X - pinnedEdge 5) = q11EdgeS001G022082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082P05LogArgument_exact : q11EdgeS001G022082P05U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082P05LogArgument := by
  have hBridge1 : q11EdgeS001G022082P05U = N3.frac (238912583068339097653) (156609604888471422500) := rfl
  have hInt2 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238912583068339097653 : Int) * (238912583068339097653 : Int) * (24526568343323132075464848599173506250000 : Int) = (57079222348386029685005167666026270108409 : Int) * 156609604888471422500 * 156609604888471422500 := rfl
  have hBridge6 : (q11EdgeS001G022082P05U * q11EdgeS001G022082P05U) = N3.frac (57079222348386029685005167666026270108409) (24526568343323132075464848599173506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05U ^ 2) = (q11EdgeS001G022082P05U * q11EdgeS001G022082P05U) := pow_two q11EdgeS001G022082P05U
  have hBridge8 : (q11EdgeS001G022082P05U ^ 2) = N3.frac (57079222348386029685005167666026270108409) (24526568343323132075464848599173506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((57079222348386029685005167666026270108409 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 24526568343323132075464848599173506250000) * (24526568343323132075464848599173506250000 : Int) = (57373879222703683861919230166026270108409 : Int) * 24526568343323132075464848599173506250000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082P05U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (57373879222703683861919230166026270108409) (24526568343323132075464848599173506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082P05LogArgument = N3.frac (57373879222703683861919230166026270108409) (24526568343323132075464848599173506250000) := rfl
  have hInt23 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57373879222703683861919230166026270108409 : Int) * 24526568343323132075464848599173506250000 = (57373879222703683861919230166026270108409 : Int) * 24526568343323132075464848599173506250000 := rfl
  have hBridge26 : ((q11EdgeS001G022082P05U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082P05AtanArgument_exact : q11EdgeS001G022082P05U / q11EdgeS001G022082Y = q11EdgeS001G022082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G022082P05U = N3.frac (238912583068339097653) (156609604888471422500) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17165572356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238912583068339097653 : Int) * 62643841955388569 * (17165572356250000000 : Int) = (238912583068339097653 : Int) * 156609604888471422500 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082P05U / q11EdgeS001G022082Y) = N3.frac (238912583068339097653) (17165572356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082P05AtanArgument = N3.frac (238912583068339097653) (17165572356250000000) := rfl
  have hInt10 : (17165572356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17165572356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (238912583068339097653 : Int) * 17165572356250000000 = (238912583068339097653 : Int) * 17165572356250000000 := rfl
  have hBridge13 : (q11EdgeS001G022082P05U / q11EdgeS001G022082Y) = q11EdgeS001G022082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082P05LogK : Int := 1
def q11EdgeS001G022082P05LogDown : Rat := ((1286018623823 : Rat) / 1099511627776)
def q11EdgeS001G022082P05LogUp : Rat := ((80376163989 : Rat) / 68719476736)
def q11EdgeS001G022082P05LogY : Rat := ((186506996047 : Rat) / 2385530251599)
theorem q11EdgeS001G022082P05LogK_exact : logRed q11EdgeS001G022082P05LogArgument = q11EdgeS001G022082P05LogK := by
  have hBridge1 : q11EdgeS001G022082P05LogArgument = N3.frac (57373879222703683861919230166026270108409) (24526568343323132075464848599173506250000) := rfl
  have hInt2 : (24526568343323132075464848599173506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5112184701971740877926053911563366882489 : Int) * 57373879222703683861919230166026270108409 + (-11958699788302294124110454257331050210543 : Int) * 24526568343323132075464848599173506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082P05LogArgument.num = (57373879222703683861919230166026270108409 : Int) ∧ q11EdgeS001G022082P05LogArgument.den = (24526568343323132075464848599173506250000 : Nat) := N3.canonical hInt2 (5112184701971740877926053911563366882489) (-11958699788302294124110454257331050210543) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57373879222703683861919230166026270108409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57373879222703683861919230166026270108409 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57373879222703683861919230166026270108409 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24526568343323132075464848599173506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24526568343323132075464848599173506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24526568343323132075464848599173506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49053136686646264150929697198347012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57373879222703683861919230166026270108409 : Int) * 1 * (49053136686646264150929697198347012500000 : Int) = (57373879222703683861919230166026270108409 : Int) * 24526568343323132075464848599173506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082P05LogArgument / pow2z (1 : Int)) = N3.frac (57373879222703683861919230166026270108409) (49053136686646264150929697198347012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49053136686646264150929697198347012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49053136686646264150929697198347012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57373879222703683861919230166026270108409 : Int) * 3 ≤ (4 : Int) * 49053136686646264150929697198347012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24090909078474005017961098295309239674773 rfl
  have hBridge42 : (q11EdgeS001G022082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49053136686646264150929697198347012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49053136686646264150929697198347012499999 rfl
  have hInt45 : (2 : Int) * 49053136686646264150929697198347012500000 ≤ (57373879222703683861919230166026270108409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74015364294818523283898296101384785325227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G022082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G022082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57373879222703683861919230166026270108409 : Int) - (Nat.log2 24526568343323132075464848599173506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G022082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G022082P05LogDown_exact : rdn (q11EdgeS001G022082P05LogArgument / pow2z q11EdgeS001G022082P05LogK) = q11EdgeS001G022082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G022082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P05LogArgument = N3.frac (57373879222703683861919230166026270108409) (24526568343323132075464848599173506250000) := rfl
  have hInt10 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49053136686646264150929697198347012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57373879222703683861919230166026270108409 : Int) * 1 * (49053136686646264150929697198347012500000 : Int) = (57373879222703683861919230166026270108409 : Int) * 24526568343323132075464848599173506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P05LogArgument / pow2z q11EdgeS001G022082P05LogK) = N3.frac (57373879222703683861919230166026270108409) (49053136686646264150929697198347012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49053136686646264150929697198347012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1286018623823 : Int) * 49053136686646264150929697198347012500000 ≤ (57373879222703683861919230166026270108409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16210454147766022244023294821252788068384 rfl
  have hInt18 : (57373879222703683861919230166026270108409 : Int) * 1099511627776 < ((1286018623823 : Int)+1) * 49053136686646264150929697198347012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32842682538880241906906402377094224431615 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082P05LogArgument / pow2z q11EdgeS001G022082P05LogK)) = N3.frac (1286018623823) 1099511627776 := root129_rdn_cert (1286018623823 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P05LogDown = N3.frac (1286018623823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286018623823 : Int) * 1099511627776 = (1286018623823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082P05LogArgument / pow2z q11EdgeS001G022082P05LogK)) = q11EdgeS001G022082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P05LogUp_exact : rup (q11EdgeS001G022082P05LogArgument / pow2z q11EdgeS001G022082P05LogK) = q11EdgeS001G022082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G022082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P05LogArgument = N3.frac (57373879222703683861919230166026270108409) (24526568343323132075464848599173506250000) := rfl
  have hInt10 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49053136686646264150929697198347012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57373879222703683861919230166026270108409 : Int) * 1 * (49053136686646264150929697198347012500000 : Int) = (57373879222703683861919230166026270108409 : Int) * 24526568343323132075464848599173506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P05LogArgument / pow2z q11EdgeS001G022082P05LogK) = N3.frac (57373879222703683861919230166026270108409) (49053136686646264150929697198347012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49053136686646264150929697198347012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1286018623824 : Int)-1) * 49053136686646264150929697198347012500000 < (57373879222703683861919230166026270108409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16210454147766022244023294821252788068383 rfl
  have hInt18 : (57373879222703683861919230166026270108409 : Int) * 1099511627776 ≤ (1286018623824 : Int) * 49053136686646264150929697198347012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32842682538880241906906402377094224431616 rfl
  have hBridge19 : (rup (q11EdgeS001G022082P05LogArgument / pow2z q11EdgeS001G022082P05LogK)) = N3.frac (1286018623824) 1099511627776 := root129_rup_cert (1286018623824 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P05LogUp = N3.frac (80376163989) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286018623824 : Int) * 68719476736 = (80376163989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082P05LogArgument / pow2z q11EdgeS001G022082P05LogK)) = q11EdgeS001G022082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P05LogY_exact : logCoordinate q11EdgeS001G022082P05LogDown = q11EdgeS001G022082P05LogY := by
  have hBridge1 : q11EdgeS001G022082P05LogDown = N3.frac (1286018623823) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1286018623823 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (186506996047 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082P05LogDown - (1 : Rat)) = N3.frac (186506996047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1286018623823 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2385530251599 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082P05LogDown + (1 : Rat)) = N3.frac (2385530251599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (186506996047 : Int) * 1099511627776 * (2385530251599 : Int) = (186506996047 : Int) * 1099511627776 * (2385530251599 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082P05LogDown - (1 : Rat)) / (q11EdgeS001G022082P05LogDown + (1 : Rat))) = N3.frac (186506996047) (2385530251599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082P05LogDown = ((q11EdgeS001G022082P05LogDown - (1 : Rat)) / (q11EdgeS001G022082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082P05LogDown = N3.frac (186506996047) (2385530251599) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt23 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186506996047 : Int) * 2385530251599 = (186506996047 : Int) * 2385530251599 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082P05LogDown = q11EdgeS001G022082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082P05LogH0 : Rat := ((255831922402051269116699138679414962238137183394899846340477947316359046924566280520008245192783116488756181505693284161642028 : Rat) / 255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265)
def q11EdgeS001G022082P05LogH1 : Rat := ((15009741779620415057849054488182680519225929214575074307166047822230537751619409533052280820300270707 : Rat) / 44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265)
def q11EdgeS001G022082P05LogH2 : Rat := ((1583648690898963564909957435024523353397938107664366557276672847907642008928 : Rat) / 7883658257614619544139770316209488244932826171390809121234001303366466978265)
def q11EdgeS001G022082P05LogH3 : Rat := ((39770402759453539851288768962066618660554401799295 : Rat) / 277068994805325076470151791245904176294762233025253)
def q11EdgeS001G022082P05LogH4 : Rat := ((776683507782767305250132 : Rat) / 6955366710470430073624979)
def q11EdgeS001G022082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P05LogP1 : Rat := ((34784859574475673626209 : Rat) / 5690754581293988242056801)
def q11EdgeS001G022082P05LogP2 : Rat := ((1209986455615991942057697127348602819451711681 : Rat) / 32384687704518515431576183392378410216270910353601)
def q11EdgeS001G022082P05LogP3 : Rat := ((42089208945619822018199173300533453029394018866298760910473233047329 : Rat) / 184293309918263833499371254145156868063364767642902031405470160338436890401)
def q11EdgeS001G022082P05LogP4 : Rat := ((1464067222774150837937362777848452244472666603136313108620999888181763665947700920751845761 : Rat) / 1048767997719192712258867817545594853013273316800718915261827617562771684336102973995320218853667201)
def q11EdgeS001G022082P05LogP5 : Rat := ((50927372751791429779616316193065370415772340049602717763574630246576923623905025203189841527212804425764735150049 : Rat) / 5968281287735018938883863436745710349994928917974783389437355684979228323792878585582125252901260085133950840426157792684001)
def q11EdgeS001G022082P05LogP6 : Rat := ((1771501509668043649890777374679080065351192574263860950893494809084572405550045108275531995042829950518033388989776119735864291554034241 : Rat) / 33964024080629242664456823604742864171017246980641178771023769603283311711728455487769260130178124216412377892287302467132329178131397104298485940801)
theorem q11EdgeS001G022082P05LogH6_exact : hsum (q11EdgeS001G022082P05LogY ^ 2) 6 0 = q11EdgeS001G022082P05LogH6 := by
  have hBridge1 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt2 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge6 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge8 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082P05LogH5_exact : hsum (q11EdgeS001G022082P05LogY ^ 2) 5 1 = q11EdgeS001G022082P05LogH5 := by
  have hBridge1 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt2 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge6 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge8 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34784859574475673626209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5690754581293988242056801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH6)) = q11EdgeS001G022082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P05LogY ^ 2) 5 0 q11EdgeS001G022082P05LogH6 q11EdgeS001G022082P05LogH5 q11EdgeS001G022082P05LogH6_exact hBridge32
theorem q11EdgeS001G022082P05LogH4_exact : hsum (q11EdgeS001G022082P05LogY ^ 2) 4 2 = q11EdgeS001G022082P05LogH4 := by
  have hBridge1 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt2 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge6 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge8 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P05LogH4 = N3.frac (776683507782767305250132) (6955366710470430073624979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62598300394233870662624811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34784859574475673626209 : Int) * (1 : Int) * (62598300394233870662624811 : Int) = (34784859574475673626209 : Int) * 5690754581293988242056801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH5) = N3.frac (34784859574475673626209) (62598300394233870662624811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62598300394233870662624811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6955366710470430073624979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62598300394233870662624811 + (34784859574475673626209 : Int) * 9) * (6955366710470430073624979 : Int) = (776683507782767305250132 : Int) * 9 * 62598300394233870662624811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH5)) = N3.frac (776683507782767305250132) (6955366710470430073624979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6955366710470430073624979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6955366710470430073624979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (776683507782767305250132 : Int) * 6955366710470430073624979 = (776683507782767305250132 : Int) * 6955366710470430073624979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH5)) = q11EdgeS001G022082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P05LogY ^ 2) 4 1 q11EdgeS001G022082P05LogH5 q11EdgeS001G022082P05LogH4 q11EdgeS001G022082P05LogH5_exact hBridge32
theorem q11EdgeS001G022082P05LogH3_exact : hsum (q11EdgeS001G022082P05LogY ^ 2) 3 3 = q11EdgeS001G022082P05LogH3 := by
  have hBridge1 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt2 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge6 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge8 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P05LogH3 = N3.frac (39770402759453539851288768962066618660554401799295) (277068994805325076470151791245904176294762233025253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P05LogH4 = N3.frac (776683507782767305250132) (6955366710470430073624979) := rfl
  have hInt19 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6955366710470430073624979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39581284972189296638593113035129168042108890432179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34784859574475673626209 : Int) * (776683507782767305250132 : Int) * (39581284972189296638593113035129168042108890432179 : Int) = (27016826752034744670807989562492945492215909588 : Int) * 5690754581293988242056801 * 6955366710470430073624979 := rfl
  have hBridge23 : ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH4) = N3.frac (27016826752034744670807989562492945492215909588) (39581284972189296638593113035129168042108890432179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39581284972189296638593113035129168042108890432179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (277068994805325076470151791245904176294762233025253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39581284972189296638593113035129168042108890432179 + (27016826752034744670807989562492945492215909588 : Int) * 7) * (277068994805325076470151791245904176294762233025253 : Int) = (39770402759453539851288768962066618660554401799295 : Int) * 7 * 39581284972189296638593113035129168042108890432179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH4)) = N3.frac (39770402759453539851288768962066618660554401799295) (277068994805325076470151791245904176294762233025253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (277068994805325076470151791245904176294762233025253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (277068994805325076470151791245904176294762233025253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39770402759453539851288768962066618660554401799295 : Int) * 277068994805325076470151791245904176294762233025253 = (39770402759453539851288768962066618660554401799295 : Int) * 277068994805325076470151791245904176294762233025253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH4)) = q11EdgeS001G022082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P05LogY ^ 2) 3 2 q11EdgeS001G022082P05LogH4 q11EdgeS001G022082P05LogH3 q11EdgeS001G022082P05LogH4_exact hBridge32
theorem q11EdgeS001G022082P05LogH2_exact : hsum (q11EdgeS001G022082P05LogY ^ 2) 2 4 = q11EdgeS001G022082P05LogH2 := by
  have hBridge1 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt2 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge6 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge8 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P05LogH2 = N3.frac (1583648690898963564909957435024523353397938107664366557276672847907642008928) (7883658257614619544139770316209488244932826171390809121234001303366466978265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P05LogH3 = N3.frac (39770402759453539851288768962066618660554401799295) (277068994805325076470151791245904176294762233025253) := rfl
  have hInt19 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (277068994805325076470151791245904176294762233025253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1576731651522923908827954063241897648986565234278161824246800260673293395653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34784859574475673626209 : Int) * (39770402759453539851288768962066618660554401799295 : Int) * (1576731651522923908827954063241897648986565234278161824246800260673293395653 : Int) = (1383407875207931216400674356525140882274574677240946605974517446869722655 : Int) * 5690754581293988242056801 * 277068994805325076470151791245904176294762233025253 := rfl
  have hBridge23 : ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH3) = N3.frac (1383407875207931216400674356525140882274574677240946605974517446869722655) (1576731651522923908827954063241897648986565234278161824246800260673293395653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1576731651522923908827954063241897648986565234278161824246800260673293395653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7883658257614619544139770316209488244932826171390809121234001303366466978265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1576731651522923908827954063241897648986565234278161824246800260673293395653 + (1383407875207931216400674356525140882274574677240946605974517446869722655 : Int) * 5) * (7883658257614619544139770316209488244932826171390809121234001303366466978265 : Int) = (1583648690898963564909957435024523353397938107664366557276672847907642008928 : Int) * 5 * 1576731651522923908827954063241897648986565234278161824246800260673293395653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH3)) = N3.frac (1583648690898963564909957435024523353397938107664366557276672847907642008928) (7883658257614619544139770316209488244932826171390809121234001303366466978265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7883658257614619544139770316209488244932826171390809121234001303366466978265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7883658257614619544139770316209488244932826171390809121234001303366466978265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1583648690898963564909957435024523353397938107664366557276672847907642008928 : Int) * 7883658257614619544139770316209488244932826171390809121234001303366466978265 = (1583648690898963564909957435024523353397938107664366557276672847907642008928 : Int) * 7883658257614619544139770316209488244932826171390809121234001303366466978265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH3)) = q11EdgeS001G022082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P05LogY ^ 2) 2 3 q11EdgeS001G022082P05LogH3 q11EdgeS001G022082P05LogH2 q11EdgeS001G022082P05LogH3_exact hBridge32
theorem q11EdgeS001G022082P05LogH1_exact : hsum (q11EdgeS001G022082P05LogY ^ 2) 1 5 = q11EdgeS001G022082P05LogH1 := by
  have hBridge1 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt2 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge6 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge8 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P05LogH1 = N3.frac (15009741779620415057849054488182680519225929214575074307166047822230537751619409533052280820300270707) (44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P05LogH2 = N3.frac (1583648690898963564909957435024523353397938107664366557276672847907642008928) (7883658257614619544139770316209488244932826171390809121234001303366466978265) := rfl
  have hInt19 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7883658257614619544139770316209488244932826171390809121234001303366466978265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34784859574475673626209 : Int) * (1583648690898963564909957435024523353397938107664366557276672847907642008928 : Int) * (44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265 : Int) = (55086997328222679342976349106605763295920808342600885839987349576200771271274533489381403312793952 : Int) * 5690754581293988242056801 * 7883658257614619544139770316209488244932826171390809121234001303366466978265 := rfl
  have hBridge23 : ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH2) = N3.frac (55086997328222679342976349106605763295920808342600885839987349576200771271274533489381403312793952) (44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265 + (55086997328222679342976349106605763295920808342600885839987349576200771271274533489381403312793952 : Int) * 3) * (44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265 : Int) = (15009741779620415057849054488182680519225929214575074307166047822230537751619409533052280820300270707 : Int) * 3 * 44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH2)) = N3.frac (15009741779620415057849054488182680519225929214575074307166047822230537751619409533052280820300270707) (44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15009741779620415057849054488182680519225929214575074307166047822230537751619409533052280820300270707 : Int) * 44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265 = (15009741779620415057849054488182680519225929214575074307166047822230537751619409533052280820300270707 : Int) * 44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH2)) = q11EdgeS001G022082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P05LogY ^ 2) 1 4 q11EdgeS001G022082P05LogH2 q11EdgeS001G022082P05LogH1 q11EdgeS001G022082P05LogH2_exact hBridge32
theorem q11EdgeS001G022082P05LogH0_exact : hsum (q11EdgeS001G022082P05LogY ^ 2) 0 6 = q11EdgeS001G022082P05LogH0 := by
  have hBridge1 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt2 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge6 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge8 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P05LogH0 = N3.frac (255831922402051269116699138679414962238137183394899846340477947316359046924566280520008245192783116488756181505693284161642028) (255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P05LogH1 = N3.frac (15009741779620415057849054488182680519225929214575074307166047822230537751619409533052280820300270707) (44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265) := rfl
  have hInt19 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34784859574475673626209 : Int) * (15009741779620415057849054488182680519225929214575074307166047822230537751619409533052280820300270707 : Int) * (255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265 : Int) = (522111760053236731111647218626241710576335237089668014546620792247613073426474358995109374229212846914951109685423030159763 : Int) * 5690754581293988242056801 * 44863964346876577135518234417228224267790025218697420263978181417963010941044404998688698250962430265 := rfl
  have hBridge23 : ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH1) = N3.frac (522111760053236731111647218626241710576335237089668014546620792247613073426474358995109374229212846914951109685423030159763) (255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265 + (522111760053236731111647218626241710576335237089668014546620792247613073426474358995109374229212846914951109685423030159763 : Int) * 1) * (255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265 : Int) = (255831922402051269116699138679414962238137183394899846340477947316359046924566280520008245192783116488756181505693284161642028 : Int) * 1 * 255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH1)) = N3.frac (255831922402051269116699138679414962238137183394899846340477947316359046924566280520008245192783116488756181505693284161642028) (255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (255831922402051269116699138679414962238137183394899846340477947316359046924566280520008245192783116488756181505693284161642028 : Int) * 255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265 = (255831922402051269116699138679414962238137183394899846340477947316359046924566280520008245192783116488756181505693284161642028 : Int) * 255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P05LogY ^ 2) * q11EdgeS001G022082P05LogH1)) = q11EdgeS001G022082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P05LogY ^ 2) 0 5 q11EdgeS001G022082P05LogH1 q11EdgeS001G022082P05LogH0 q11EdgeS001G022082P05LogH1_exact hBridge32
theorem q11EdgeS001G022082P05LogP0_exact : (q11EdgeS001G022082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P05LogP0 := by
  have hBridge1 : q11EdgeS001G022082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082P05LogP1_exact : (q11EdgeS001G022082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P05LogP1 := by
  have hBridge1 : q11EdgeS001G022082P05LogP1 = N3.frac (34784859574475673626209) (5690754581293988242056801) := rfl
  have hBridge2 : q11EdgeS001G022082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt4 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge8 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge10 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34784859574475673626209 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 1 * 5690754581293988242056801 := rfl
  have hBridge15 : (q11EdgeS001G022082P05LogP0 * (q11EdgeS001G022082P05LogY ^ 2)) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34784859574475673626209 : Int) * 5690754581293988242056801 = (34784859574475673626209 : Int) * 5690754581293988242056801 := rfl
  have hBridge19 : (q11EdgeS001G022082P05LogP0 * (q11EdgeS001G022082P05LogY ^ 2)) = q11EdgeS001G022082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P05LogY ^ 2) 0 q11EdgeS001G022082P05LogP0 q11EdgeS001G022082P05LogP1 q11EdgeS001G022082P05LogP0_exact hBridge19
theorem q11EdgeS001G022082P05LogP2_exact : (q11EdgeS001G022082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P05LogP2 := by
  have hBridge1 : q11EdgeS001G022082P05LogP2 = N3.frac (1209986455615991942057697127348602819451711681) (32384687704518515431576183392378410216270910353601) := rfl
  have hBridge2 : q11EdgeS001G022082P05LogP1 = N3.frac (34784859574475673626209) (5690754581293988242056801) := rfl
  have hBridge3 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt4 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge8 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge10 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge9.trans hBridge8
  have hInt11 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32384687704518515431576183392378410216270910353601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34784859574475673626209 : Int) * (34784859574475673626209 : Int) * (32384687704518515431576183392378410216270910353601 : Int) = (1209986455615991942057697127348602819451711681 : Int) * 5690754581293988242056801 * 5690754581293988242056801 := rfl
  have hBridge15 : (q11EdgeS001G022082P05LogP1 * (q11EdgeS001G022082P05LogY ^ 2)) = N3.frac (1209986455615991942057697127348602819451711681) (32384687704518515431576183392378410216270910353601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32384687704518515431576183392378410216270910353601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32384687704518515431576183392378410216270910353601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1209986455615991942057697127348602819451711681 : Int) * 32384687704518515431576183392378410216270910353601 = (1209986455615991942057697127348602819451711681 : Int) * 32384687704518515431576183392378410216270910353601 := rfl
  have hBridge19 : (q11EdgeS001G022082P05LogP1 * (q11EdgeS001G022082P05LogY ^ 2)) = q11EdgeS001G022082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P05LogY ^ 2) 1 q11EdgeS001G022082P05LogP1 q11EdgeS001G022082P05LogP2 q11EdgeS001G022082P05LogP1_exact hBridge19
theorem q11EdgeS001G022082P05LogP3_exact : (q11EdgeS001G022082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P05LogP3 := by
  have hBridge1 : q11EdgeS001G022082P05LogP3 = N3.frac (42089208945619822018199173300533453029394018866298760910473233047329) (184293309918263833499371254145156868063364767642902031405470160338436890401) := rfl
  have hBridge2 : q11EdgeS001G022082P05LogP2 = N3.frac (1209986455615991942057697127348602819451711681) (32384687704518515431576183392378410216270910353601) := rfl
  have hBridge3 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt4 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge8 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge10 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge9.trans hBridge8
  have hInt11 : (32384687704518515431576183392378410216270910353601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184293309918263833499371254145156868063364767642902031405470160338436890401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1209986455615991942057697127348602819451711681 : Int) * (34784859574475673626209 : Int) * (184293309918263833499371254145156868063364767642902031405470160338436890401 : Int) = (42089208945619822018199173300533453029394018866298760910473233047329 : Int) * 32384687704518515431576183392378410216270910353601 * 5690754581293988242056801 := rfl
  have hBridge15 : (q11EdgeS001G022082P05LogP2 * (q11EdgeS001G022082P05LogY ^ 2)) = N3.frac (42089208945619822018199173300533453029394018866298760910473233047329) (184293309918263833499371254145156868063364767642902031405470160338436890401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184293309918263833499371254145156868063364767642902031405470160338436890401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184293309918263833499371254145156868063364767642902031405470160338436890401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42089208945619822018199173300533453029394018866298760910473233047329 : Int) * 184293309918263833499371254145156868063364767642902031405470160338436890401 = (42089208945619822018199173300533453029394018866298760910473233047329 : Int) * 184293309918263833499371254145156868063364767642902031405470160338436890401 := rfl
  have hBridge19 : (q11EdgeS001G022082P05LogP2 * (q11EdgeS001G022082P05LogY ^ 2)) = q11EdgeS001G022082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P05LogY ^ 2) 2 q11EdgeS001G022082P05LogP2 q11EdgeS001G022082P05LogP3 q11EdgeS001G022082P05LogP2_exact hBridge19
theorem q11EdgeS001G022082P05LogP4_exact : (q11EdgeS001G022082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P05LogP4 := by
  have hBridge1 : q11EdgeS001G022082P05LogP4 = N3.frac (1464067222774150837937362777848452244472666603136313108620999888181763665947700920751845761) (1048767997719192712258867817545594853013273316800718915261827617562771684336102973995320218853667201) := rfl
  have hBridge2 : q11EdgeS001G022082P05LogP3 = N3.frac (42089208945619822018199173300533453029394018866298760910473233047329) (184293309918263833499371254145156868063364767642902031405470160338436890401) := rfl
  have hBridge3 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt4 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge8 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge10 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge9.trans hBridge8
  have hInt11 : (184293309918263833499371254145156868063364767642902031405470160338436890401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1048767997719192712258867817545594853013273316800718915261827617562771684336102973995320218853667201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42089208945619822018199173300533453029394018866298760910473233047329 : Int) * (34784859574475673626209 : Int) * (1048767997719192712258867817545594853013273316800718915261827617562771684336102973995320218853667201 : Int) = (1464067222774150837937362777848452244472666603136313108620999888181763665947700920751845761 : Int) * 184293309918263833499371254145156868063364767642902031405470160338436890401 * 5690754581293988242056801 := rfl
  have hBridge15 : (q11EdgeS001G022082P05LogP3 * (q11EdgeS001G022082P05LogY ^ 2)) = N3.frac (1464067222774150837937362777848452244472666603136313108620999888181763665947700920751845761) (1048767997719192712258867817545594853013273316800718915261827617562771684336102973995320218853667201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1048767997719192712258867817545594853013273316800718915261827617562771684336102973995320218853667201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048767997719192712258867817545594853013273316800718915261827617562771684336102973995320218853667201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1464067222774150837937362777848452244472666603136313108620999888181763665947700920751845761 : Int) * 1048767997719192712258867817545594853013273316800718915261827617562771684336102973995320218853667201 = (1464067222774150837937362777848452244472666603136313108620999888181763665947700920751845761 : Int) * 1048767997719192712258867817545594853013273316800718915261827617562771684336102973995320218853667201 := rfl
  have hBridge19 : (q11EdgeS001G022082P05LogP3 * (q11EdgeS001G022082P05LogY ^ 2)) = q11EdgeS001G022082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P05LogY ^ 2) 3 q11EdgeS001G022082P05LogP3 q11EdgeS001G022082P05LogP4 q11EdgeS001G022082P05LogP3_exact hBridge19
theorem q11EdgeS001G022082P05LogP5_exact : (q11EdgeS001G022082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P05LogP5 := by
  have hBridge1 : q11EdgeS001G022082P05LogP5 = N3.frac (50927372751791429779616316193065370415772340049602717763574630246576923623905025203189841527212804425764735150049) (5968281287735018938883863436745710349994928917974783389437355684979228323792878585582125252901260085133950840426157792684001) := rfl
  have hBridge2 : q11EdgeS001G022082P05LogP4 = N3.frac (1464067222774150837937362777848452244472666603136313108620999888181763665947700920751845761) (1048767997719192712258867817545594853013273316800718915261827617562771684336102973995320218853667201) := rfl
  have hBridge3 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt4 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge8 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge10 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge9.trans hBridge8
  have hInt11 : (1048767997719192712258867817545594853013273316800718915261827617562771684336102973995320218853667201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5968281287735018938883863436745710349994928917974783389437355684979228323792878585582125252901260085133950840426157792684001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1464067222774150837937362777848452244472666603136313108620999888181763665947700920751845761 : Int) * (34784859574475673626209 : Int) * (5968281287735018938883863436745710349994928917974783389437355684979228323792878585582125252901260085133950840426157792684001 : Int) = (50927372751791429779616316193065370415772340049602717763574630246576923623905025203189841527212804425764735150049 : Int) * 1048767997719192712258867817545594853013273316800718915261827617562771684336102973995320218853667201 * 5690754581293988242056801 := rfl
  have hBridge15 : (q11EdgeS001G022082P05LogP4 * (q11EdgeS001G022082P05LogY ^ 2)) = N3.frac (50927372751791429779616316193065370415772340049602717763574630246576923623905025203189841527212804425764735150049) (5968281287735018938883863436745710349994928917974783389437355684979228323792878585582125252901260085133950840426157792684001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5968281287735018938883863436745710349994928917974783389437355684979228323792878585582125252901260085133950840426157792684001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5968281287735018938883863436745710349994928917974783389437355684979228323792878585582125252901260085133950840426157792684001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50927372751791429779616316193065370415772340049602717763574630246576923623905025203189841527212804425764735150049 : Int) * 5968281287735018938883863436745710349994928917974783389437355684979228323792878585582125252901260085133950840426157792684001 = (50927372751791429779616316193065370415772340049602717763574630246576923623905025203189841527212804425764735150049 : Int) * 5968281287735018938883863436745710349994928917974783389437355684979228323792878585582125252901260085133950840426157792684001 := rfl
  have hBridge19 : (q11EdgeS001G022082P05LogP4 * (q11EdgeS001G022082P05LogY ^ 2)) = q11EdgeS001G022082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P05LogY ^ 2) 4 q11EdgeS001G022082P05LogP4 q11EdgeS001G022082P05LogP5 q11EdgeS001G022082P05LogP4_exact hBridge19
theorem q11EdgeS001G022082P05LogP6_exact : (q11EdgeS001G022082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P05LogP6 := by
  have hBridge1 : q11EdgeS001G022082P05LogP6 = N3.frac (1771501509668043649890777374679080065351192574263860950893494809084572405550045108275531995042829950518033388989776119735864291554034241) (33964024080629242664456823604742864171017246980641178771023769603283311711728455487769260130178124216412377892287302467132329178131397104298485940801) := rfl
  have hBridge2 : q11EdgeS001G022082P05LogP5 = N3.frac (50927372751791429779616316193065370415772340049602717763574630246576923623905025203189841527212804425764735150049) (5968281287735018938883863436745710349994928917974783389437355684979228323792878585582125252901260085133950840426157792684001) := rfl
  have hBridge3 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hInt4 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge8 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge10 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge9.trans hBridge8
  have hInt11 : (5968281287735018938883863436745710349994928917974783389437355684979228323792878585582125252901260085133950840426157792684001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33964024080629242664456823604742864171017246980641178771023769603283311711728455487769260130178124216412377892287302467132329178131397104298485940801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50927372751791429779616316193065370415772340049602717763574630246576923623905025203189841527212804425764735150049 : Int) * (34784859574475673626209 : Int) * (33964024080629242664456823604742864171017246980641178771023769603283311711728455487769260130178124216412377892287302467132329178131397104298485940801 : Int) = (1771501509668043649890777374679080065351192574263860950893494809084572405550045108275531995042829950518033388989776119735864291554034241 : Int) * 5968281287735018938883863436745710349994928917974783389437355684979228323792878585582125252901260085133950840426157792684001 * 5690754581293988242056801 := rfl
  have hBridge15 : (q11EdgeS001G022082P05LogP5 * (q11EdgeS001G022082P05LogY ^ 2)) = N3.frac (1771501509668043649890777374679080065351192574263860950893494809084572405550045108275531995042829950518033388989776119735864291554034241) (33964024080629242664456823604742864171017246980641178771023769603283311711728455487769260130178124216412377892287302467132329178131397104298485940801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33964024080629242664456823604742864171017246980641178771023769603283311711728455487769260130178124216412377892287302467132329178131397104298485940801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33964024080629242664456823604742864171017246980641178771023769603283311711728455487769260130178124216412377892287302467132329178131397104298485940801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1771501509668043649890777374679080065351192574263860950893494809084572405550045108275531995042829950518033388989776119735864291554034241 : Int) * 33964024080629242664456823604742864171017246980641178771023769603283311711728455487769260130178124216412377892287302467132329178131397104298485940801 = (1771501509668043649890777374679080065351192574263860950893494809084572405550045108275531995042829950518033388989776119735864291554034241 : Int) * 33964024080629242664456823604742864171017246980641178771023769603283311711728455487769260130178124216412377892287302467132329178131397104298485940801 := rfl
  have hBridge19 : (q11EdgeS001G022082P05LogP5 * (q11EdgeS001G022082P05LogY ^ 2)) = q11EdgeS001G022082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P05LogY ^ 2) 5 q11EdgeS001G022082P05LogP5 q11EdgeS001G022082P05LogP6 q11EdgeS001G022082P05LogP5_exact hBridge19
def q11EdgeS001G022082P05LogPositive : QI := ⟨((934400365523 : Rat) / 1099511627776), ((934400365525 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082P05LogPositive_exact : logPos q11EdgeS001G022082P05LogArgument q11EdgeS001G022082P05LogK = q11EdgeS001G022082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082P05LogArgument q11EdgeS001G022082P05LogK q11EdgeS001G022082P05LogDown q11EdgeS001G022082P05LogUp q11EdgeS001G022082P05LogY q11EdgeS001G022082P05LogH0 q11EdgeS001G022082P05LogP6 q11EdgeS001G022082P05LogPositive
    q11EdgeS001G022082P05LogDown_exact q11EdgeS001G022082P05LogUp_exact q11EdgeS001G022082P05LogY_exact q11EdgeS001G022082P05LogH0_exact q11EdgeS001G022082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P05LogDown = N3.frac (1286018623823) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082P05LogUp = N3.frac (80376163989) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G022082P05LogY = N3.frac (186506996047) (2385530251599) := rfl
  have hBridge7 : q11EdgeS001G022082P05LogH0 = N3.frac (255831922402051269116699138679414962238137183394899846340477947316359046924566280520008245192783116488756181505693284161642028) (255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265) := rfl
  have hBridge8 : q11EdgeS001G022082P05LogP6 = N3.frac (1771501509668043649890777374679080065351192574263860950893494809084572405550045108275531995042829950518033388989776119735864291554034241) (33964024080629242664456823604742864171017246980641178771023769603283311711728455487769260130178124216412377892287302467132329178131397104298485940801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1286018623823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1286018623822 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2385530251599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2385530251598 rfl
  have hInt15 : (0 : Int) * 2385530251599 ≤ (186506996047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186506996047 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G022082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186506996047 : Int) * (255831922402051269116699138679414962238137183394899846340477947316359046924566280520008245192783116488756181505693284161642028 : Int) * (609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735 : Int) = (47714443340135786793839539439369951162420905936076299681384427936222851023192770788134670890577807459896789664029151857129817425225063316 : Int) * 2385530251599 * 255309810641998032385587491460788720527560848157810178325931326524111433851139806161013135818553903641841230396007861131482265 := rfl
  have hBridge21 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogH0) = N3.frac (47714443340135786793839539439369951162420905936076299681384427936222851023192770788134670890577807459896789664029151857129817425225063316) (609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (47714443340135786793839539439369951162420905936076299681384427936222851023192770788134670890577807459896789664029151857129817425225063316 : Int) * (609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735 : Int) = (95428886680271573587679078878739902324841811872152599362768855872445702046385541576269341781155614919793579328058303714259634850450126632 : Int) * 1 * 609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogH0)) = N3.frac (95428886680271573587679078878739902324841811872152599362768855872445702046385541576269341781155614919793579328058303714259634850450126632) (609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33964024080629242664456823604742864171017246980641178771023769603283311711728455487769260130178124216412377892287302467132329178131397104298485940801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81022206910377971915578511548494606895586655753497274275980270712529847004157525778905875385601900154664094558525993976011198652334680622898547210753773749590799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186506996047 : Int) * (1771501509668043649890777374679080065351192574263860950893494809084572405550045108275531995042829950518033388989776119735864291554034241 : Int) * (81022206910377971915578511548494606895586655753497274275980270712529847004157525778905875385601900154664094558525993976011198652334680622898547210753773749590799 : Int) = (330397425060912349292402667801028223642051375114965668303250697475951365330607543869816332786275109176960058882530188086991840108996719673089645327 : Int) * 2385530251599 * 33964024080629242664456823604742864171017246980641178771023769603283311711728455487769260130178124216412377892287302467132329178131397104298485940801 := rfl
  have hBridge31 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogP6) = N3.frac (330397425060912349292402667801028223642051375114965668303250697475951365330607543869816332786275109176960058882530188086991840108996719673089645327) (81022206910377971915578511548494606895586655753497274275980270712529847004157525778905875385601900154664094558525993976011198652334680622898547210753773749590799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2385530251599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (186506996047 : Int) * (186506996047 : Int) * (5690754581293988242056801 : Int) = (34784859574475673626209 : Int) * 2385530251599 * 2385530251599 := rfl
  have hBridge36 : (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) = N3.frac (34784859574475673626209) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G022082P05LogY ^ 2) = (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogY) := pow_two q11EdgeS001G022082P05LogY
  have hBridge38 : (q11EdgeS001G022082P05LogY ^ 2) = N3.frac (34784859574475673626209) (5690754581293988242056801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5690754581293988242056801 - (34784859574475673626209 : Int) * 1) * (5690754581293988242056801 : Int) = (5655969721719512568430592 : Int) * 1 * 5690754581293988242056801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G022082P05LogY ^ 2)) = N3.frac (5655969721719512568430592) (5690754581293988242056801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81022206910377971915578511548494606895586655753497274275980270712529847004157525778905875385601900154664094558525993976011198652334680622898547210753773749590799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5690754581293988242056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80526956930866333472554335666032374708494639840085658568705848199604505061566335225362091127857690022700333383924377287956618978773484654401933625590153224388608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5655969721719512568430592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (330397425060912349292402667801028223642051375114965668303250697475951365330607543869816332786275109176960058882530188086991840108996719673089645327 : Int) * 5690754581293988242056801 * (80526956930866333472554335666032374708494639840085658568705848199604505061566335225362091127857690022700333383924377287956618978773484654401933625590153224388608 : Int) = (330397425060912349292402667801028223642051375114965668303250697475951365330607543869816332786275109176960058882530188086991840108996719673089645327 : Int) * 81022206910377971915578511548494606895586655753497274275980270712529847004157525778905875385601900154664094558525993976011198652334680622898547210753773749590799 * (5655969721719512568430592 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogP6) / ((1 : Rat) - (q11EdgeS001G022082P05LogY ^ 2))) = N3.frac (330397425060912349292402667801028223642051375114965668303250697475951365330607543869816332786275109176960058882530188086991840108996719673089645327) (80526956930866333472554335666032374708494639840085658568705848199604505061566335225362091127857690022700333383924377287956618978773484654401933625590153224388608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (80526956930866333472554335666032374708494639840085658568705848199604505061566335225362091127857690022700333383924377287956618978773484654401933625590153224388608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40263478465433166736277167833016187354247319920042829284352924099802252530783167612681045563928845011350166691962188643978309489386742327200966812795076612194304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (330397425060912349292402667801028223642051375114965668303250697475951365330607543869816332786275109176960058882530188086991840108996719673089645327 : Int) * (40263478465433166736277167833016187354247319920042829284352924099802252530783167612681045563928845011350166691962188643978309489386742327200966812795076612194304 : Int) = (330397425060912349292402667801028223642051375114965668303250697475951365330607543869816332786275109176960058882530188086991840108996719673089645327 : Int) * 1 * 80526956930866333472554335666032374708494639840085658568705848199604505061566335225362091127857690022700333383924377287956618978773484654401933625590153224388608 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogP6) / ((1 : Rat) - (q11EdgeS001G022082P05LogY ^ 2)))) = N3.frac (330397425060912349292402667801028223642051375114965668303250697475951365330607543869816332786275109176960058882530188086991840108996719673089645327) (40263478465433166736277167833016187354247319920042829284352924099802252530783167612681045563928845011350166691962188643978309489386742327200966812795076612194304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G022082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G022082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G022082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G022082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((80376163989 : Int) * 1099511627776 - (1286018623823 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G022082P05LogUp - q11EdgeS001G022082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1286018623823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1286018623823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1286018623823 : Int) = (1 : Int) * 1099511627776 * (1286018623823 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G022082P05LogUp - q11EdgeS001G022082P05LogDown) / q11EdgeS001G022082P05LogDown) = N3.frac (1) (1286018623823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40263478465433166736277167833016187354247319920042829284352924099802252530783167612681045563928845011350166691962188643978309489386742327200966812795076612194304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((95428886680271573587679078878739902324841811872152599362768855872445702046385541576269341781155614919793579328058303714259634850450126632 : Int) * 40263478465433166736277167833016187354247319920042829284352924099802252530783167612681045563928845011350166691962188643978309489386742327200966812795076612194304 - (330397425060912349292402667801028223642051375114965668303250697475951365330607543869816332786275109176960058882530188086991840108996719673089645327 : Int) * 609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735) * (15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040 : Int) = (2428843021384456099311637983463543757581830956883095357354207788740007047088805327823431109171546812275245486323218861007504870398958527085133410449908254048816753 : Int) * 609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735 * 40263478465433166736277167833016187354247319920042829284352924099802252530783167612681045563928845011350166691962188643978309489386742327200966812795076612194304 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogP6) / ((1 : Rat) - (q11EdgeS001G022082P05LogY ^ 2))))) = N3.frac (2428843021384456099311637983463543757581830956883095357354207788740007047088805327823431109171546812275245486323218861007504870398958527085133410449908254048816753) (15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G022082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1478332444113900107714339219637988293779870812341355254600131585924517366824294999206753019534359486519795816078705084603466906873120860669362280171022843904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2428843021384456099311637983463543757581830956883095357354207788740007047088805327823431109171546812275245486323218861007504870398958527085133410449908254048816753 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040) * (1478332444113900107714339219637988293779870812341355254600131585924517366824294999206753019534359486519795816078705084603466906873120860669362280171022843904000000000000000000000 : Int) = (1256334486375533978402487103366664243167419382561786278919161263832060962829026840675982406074493792362462055571809554275250940988275209695116859247647705113873298300595347634593 : Int) * 15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogP6) / ((1 : Rat) - (q11EdgeS001G022082P05LogY ^ 2))))) + ((q11EdgeS001G022082P05LogK : Rat) * L2.lo)) = N3.frac (1256334486375533978402487103366664243167419382561786278919161263832060962829026840675982406074493792362462055571809554275250940988275209695116859247647705113873298300595347634593) (1478332444113900107714339219637988293779870812341355254600131585924517366824294999206753019534359486519795816078705084603466906873120860669362280171022843904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40263478465433166736277167833016187354247319920042829284352924099802252530783167612681045563928845011350166691962188643978309489386742327200966812795076612194304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((95428886680271573587679078878739902324841811872152599362768855872445702046385541576269341781155614919793579328058303714259634850450126632 : Int) * 40263478465433166736277167833016187354247319920042829284352924099802252530783167612681045563928845011350166691962188643978309489386742327200966812795076612194304 + (330397425060912349292402667801028223642051375114965668303250697475951365330607543869816332786275109176960058882530188086991840108996719673089645327 : Int) * 609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735) * (15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040 : Int) = (2428843021384710505328934885972498907636037748615299736913046312304600550125861810374735676980326570851490918157285120252844418643785510802017337924056533075718543 : Int) * 609049276816498613912853478685882580523093526119682750358742013989059370934822187304205756193978852567065112730200359370166740445256391735 * 40263478465433166736277167833016187354247319920042829284352924099802252530783167612681045563928845011350166691962188643978309489386742327200966812795076612194304 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogP6) / ((1 : Rat) - (q11EdgeS001G022082P05LogY ^ 2))))) = N3.frac (2428843021384710505328934885972498907636037748615299736913046312304600550125861810374735676980326570851490918157285120252844418643785510802017337924056533075718543) (15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1286018623823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2428843021384710505328934885972498907636037748615299736913046312304600550125861810374735676980326570851490918157285120252844418643785510802017337924056533075718543 : Int) * 1286018623823 + (1 : Int) * 15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040) * (15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040 : Int) = (2428843021396764327040404358156749954837297928410338436129379231473714233561411332550585429647677995432596990444015540862333762303408330526568337029352460006683023 : Int) * 15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040 * 1286018623823 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogP6) / ((1 : Rat) - (q11EdgeS001G022082P05LogY ^ 2))))) + ((q11EdgeS001G022082P05LogUp - q11EdgeS001G022082P05LogDown) / q11EdgeS001G022082P05LogDown)) = N3.frac (2428843021396764327040404358156749954837297928410338436129379231473714233561411332550585429647677995432596990444015540862333762303408330526568337029352460006683023) (15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G022082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1478332444113900107714339219637988293779870812341355254600131585924517366824294999206753019534359486519795816078705084603466906873120860669362280171022843904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2428843021396764327040404358156749954837297928410338436129379231473714233561411332550585429647677995432596990444015540862333762303408330526568337029352460006683023 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040) * (1478332444113900107714339219637988293779870812341355254600131585924517366824294999206753019534359486519795816078705084603466906873120860669362280171022843904000000000000000000000 : Int) = (1256334486376707782470505808153193590248502077678111114782899959062823795065038525141922708704010651673397429513508514120240594201857748878673089385745287144535705433976819697247 : Int) * 15501439209191769193466709615711232131385218169216489274475875778423867224351519530882202542112605329369814176405442627931649153413895795972372222926104495694807040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogP6) / ((1 : Rat) - (q11EdgeS001G022082P05LogY ^ 2))))) + ((q11EdgeS001G022082P05LogUp - q11EdgeS001G022082P05LogDown) / q11EdgeS001G022082P05LogDown)) + ((q11EdgeS001G022082P05LogK : Rat) * L2.hi)) = N3.frac (1256334486376707782470505808153193590248502077678111114782899959062823795065038525141922708704010651673397429513508514120240594201857748878673089385745287144535705433976819697247) (1478332444113900107714339219637988293779870812341355254600131585924517366824294999206753019534359486519795816078705084603466906873120860669362280171022843904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1478332444113900107714339219637988293779870812341355254600131585924517366824294999206753019534359486519795816078705084603466906873120860669362280171022843904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (934400365523 : Int) * 1478332444113900107714339219637988293779870812341355254600131585924517366824294999206753019534359486519795816078705084603466906873120860669362280171022843904000000000000000000000 ≤ (1256334486375533978402487103366664243167419382561786278919161263832060962829026840675982406074493792362462055571809554275250940988275209695116859247647705113873298300595347634593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1350028521128184211377330335957977058281211081069274020868035289026410598073006988014236493878209601527181889052064781615860749337205550809326652065097332917605227603940677255168 rfl
  have hInt114 : (1256334486375533978402487103366664243167419382561786278919161263832060962829026840675982406074493792362462055571809554275250940988275209695116859247647705113873298300595347634593 : Int) * 1099511627776 < ((934400365523 : Int)+1) * 1478332444113900107714339219637988293779870812341355254600131585924517366824294999206753019534359486519795816078705084603466906873120860669362280171022843904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128303922985715896337008883680011235498659731272081233732096296898106768751288011192516525656149884992613927026640302987606157535915309860035628105925510986394772396059322744831 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogP6) / ((1 : Rat) - (q11EdgeS001G022082P05LogY ^ 2))))) + ((q11EdgeS001G022082P05LogK : Rat) * L2.lo))) = N3.frac (934400365523) 1099511627776 := root129_rdn_cert (934400365523 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1478332444113900107714339219637988293779870812341355254600131585924517366824294999206753019534359486519795816078705084603466906873120860669362280171022843904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((934400365525 : Int)-1) * 1478332444113900107714339219637988293779870812341355254600131585924517366824294999206753019534359486519795816078705084603466906873120860669362280171022843904000000000000000000000 < (1256334486376707782470505808153193590248502077678111114782899959062823795065038525141922708704010651673397429513508514120240594201857748878673089385745287144535705433976819697247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162307298531620826715076123035697128316786220043274492562313325119106224550427363429618519745584834784062735103993939756280892707297341705706062357385299768301522371708475932671 rfl
  have hInt118 : (1256334486376707782470505808153193590248502077678111114782899959062823795065038525141922708704010651673397429513508514120240594201857748878673089385745287144535705433976819697247 : Int) * 1099511627776 ≤ (934400365525 : Int) * 1478332444113900107714339219637988293779870812341355254600131585924517366824294999206753019534359486519795816078705084603466906873120860669362280171022843904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316025145582279280999263096602291165463084592298080762037818260805411142273867635777134499788774651735733080974711144847186014165823518963656217813637544135698477628291524067328 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogP6) / ((1 : Rat) - (q11EdgeS001G022082P05LogY ^ 2))))) + ((q11EdgeS001G022082P05LogUp - q11EdgeS001G022082P05LogDown) / q11EdgeS001G022082P05LogDown)) + ((q11EdgeS001G022082P05LogK : Rat) * L2.hi))) = N3.frac (934400365525) 1099511627776 := root129_rup_cert (934400365525 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G022082P05LogPositive.lo = N3.frac (934400365523) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G022082P05LogPositive.hi = N3.frac (934400365525) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (934400365523 : Int) * 1099511627776 = (934400365523 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogP6) / ((1 : Rat) - (q11EdgeS001G022082P05LogY ^ 2))))) + ((q11EdgeS001G022082P05LogK : Rat) * L2.lo))) = q11EdgeS001G022082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (934400365525 : Int) * 1099511627776 = (934400365525 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082P05LogY * q11EdgeS001G022082P05LogP6) / ((1 : Rat) - (q11EdgeS001G022082P05LogY ^ 2))))) + ((q11EdgeS001G022082P05LogUp - q11EdgeS001G022082P05LogDown) / q11EdgeS001G022082P05LogDown)) + ((q11EdgeS001G022082P05LogK : Rat) * L2.hi))) = q11EdgeS001G022082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G022082P05LogValue : QI := ⟨((934400365523 : Rat) / 1099511627776), ((934400365525 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082P05LogValue_exact : logI q11EdgeS001G022082P05LogArgument = q11EdgeS001G022082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082P05LogArgument q11EdgeS001G022082P05LogK q11EdgeS001G022082P05LogPositive q11EdgeS001G022082P05LogValue q11EdgeS001G022082P05LogK_exact q11EdgeS001G022082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P05LogArgument = N3.frac (57373879222703683861919230166026270108409) (24526568343323132075464848599173506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24526568343323132075464848599173506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24526568343323132075464848599173506249999 rfl
  have hInt7 : (0 : Int) * 24526568343323132075464848599173506250000 < (57373879222703683861919230166026270108409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57373879222703683861919230166026270108408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P05LogPositive.lo = N3.frac (934400365523) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G022082P05LogPositive.hi = N3.frac (934400365525) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G022082P05LogValue.lo = N3.frac (934400365523) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G022082P05LogValue.hi = N3.frac (934400365525) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (934400365523 : Int) * 1099511627776 = (934400365523 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G022082P05LogPositive.lo = q11EdgeS001G022082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (934400365525 : Int) * 1099511627776 = (934400365525 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G022082P05LogPositive.hi = q11EdgeS001G022082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082P05AtanMagnitude : Rat := ((238912583068339097653 : Rat) / 17165572356250000000)
def q11EdgeS001G022082P05AtanReduced : Rat := ((17165572356250000000 : Rat) / 238912583068339097653)
def q11EdgeS001G022082P05AtanRatio : Rat := ((17165572356250000000 : Rat) / 238912583068339097653)
def q11EdgeS001G022082P05AtanDown : Rat := ((39499272413 : Rat) / 549755813888)
def q11EdgeS001G022082P05AtanUp : Rat := ((78998544827 : Rat) / 1099511627776)
def q11EdgeS001G022082P05AtanIndex : Nat := 0
theorem q11EdgeS001G022082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082P05AtanArgument = q11EdgeS001G022082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082P05AtanArgument = N3.frac (238912583068339097653) (17165572356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17165572356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17165572356249999999 rfl
  have hInt5 : (0 : Int) * 17165572356250000000 ≤ (238912583068339097653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238912583068339097653 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082P05AtanMagnitude = N3.frac (238912583068339097653) (17165572356250000000) := rfl
  have hInt8 : (17165572356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17165572356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (238912583068339097653 : Int) * 17165572356250000000 = (238912583068339097653 : Int) * 17165572356250000000 := rfl
  have hBridge11 : q11EdgeS001G022082P05AtanArgument = q11EdgeS001G022082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082P05AtanMagnitude = q11EdgeS001G022082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G022082P05AtanMagnitude = N3.frac (238912583068339097653) (17165572356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17165572356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17165572356249999999 rfl
  have hInt5 : (1 : Int) * 17165572356250000000 < (238912583068339097653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221747010712089097652 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17165572356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (238912583068339097653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (238912583068339097653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 17165572356250000000 * (238912583068339097653 : Int) = (17165572356250000000 : Int) * 1 * (238912583068339097653 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082P05AtanMagnitude) = N3.frac (17165572356250000000) (238912583068339097653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082P05AtanReduced = N3.frac (17165572356250000000) (238912583068339097653) := rfl
  have hInt14 : (238912583068339097653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (238912583068339097653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17165572356250000000 : Int) * 238912583068339097653 = (17165572356250000000 : Int) * 238912583068339097653 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082P05AtanMagnitude) = q11EdgeS001G022082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082P05AtanIndex_exact : atIdx q11EdgeS001G022082P05AtanReduced = q11EdgeS001G022082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G022082P05AtanReduced = N3.frac (17165572356250000000) (238912583068339097653) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (238912583068339097653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238912583068339097652 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (17165572356250000000 : Int) * 8 < (1 : Int) * 238912583068339097653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101588004218339097652 rfl
  have hBridge13 : q11EdgeS001G022082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082P05AtanIndex]
theorem q11EdgeS001G022082P05AtanRatio_exact : (q11EdgeS001G022082P05AtanReduced - (q11EdgeS001G022082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082P05AtanReduced * ((q11EdgeS001G022082P05AtanIndex : Rat) / 4)) = q11EdgeS001G022082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G022082P05AtanReduced = N3.frac (17165572356250000000) (238912583068339097653) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (238912583068339097653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238912583068339097653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((17165572356250000000 : Int) * 1 - (0 : Int) * 238912583068339097653) * (238912583068339097653 : Int) = (17165572356250000000 : Int) * 238912583068339097653 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082P05AtanReduced - ((q11EdgeS001G022082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (17165572356250000000) (238912583068339097653) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (238912583068339097653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17165572356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 238912583068339097653 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082P05AtanReduced * ((q11EdgeS001G022082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082P05AtanReduced * ((q11EdgeS001G022082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (238912583068339097653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238912583068339097653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17165572356250000000 : Int) * 1 * (238912583068339097653 : Int) = (17165572356250000000 : Int) * 238912583068339097653 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P05AtanReduced - ((q11EdgeS001G022082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P05AtanReduced * ((q11EdgeS001G022082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (17165572356250000000) (238912583068339097653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082P05AtanRatio = N3.frac (17165572356250000000) (238912583068339097653) := rfl
  have hInt35 : (238912583068339097653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (238912583068339097653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (17165572356250000000 : Int) * 238912583068339097653 = (17165572356250000000 : Int) * 238912583068339097653 := rfl
  have hBridge38 : ((q11EdgeS001G022082P05AtanReduced - ((q11EdgeS001G022082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P05AtanReduced * ((q11EdgeS001G022082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082P05AtanDown_exact : rdn q11EdgeS001G022082P05AtanRatio = q11EdgeS001G022082P05AtanDown := by
  have hBridge1 : q11EdgeS001G022082P05AtanRatio = N3.frac (17165572356250000000) (238912583068339097653) := rfl
  have hInt2 : 0 < (238912583068339097653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78998544826 : Int) * 238912583068339097653 ≤ (17165572356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107510439891088106622 rfl
  have hInt4 : (17165572356250000000 : Int) * 1099511627776 < ((78998544826 : Int)+1) * 238912583068339097653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131402143177250991030 rfl
  have hBridge5 : (rdn q11EdgeS001G022082P05AtanRatio) = N3.frac (78998544826) 1099511627776 := root129_rdn_cert (78998544826 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78998544826 : Int) * 549755813888 = (39499272413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082P05AtanRatio) = q11EdgeS001G022082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082P05AtanUp_exact : rup q11EdgeS001G022082P05AtanRatio = q11EdgeS001G022082P05AtanUp := by
  have hBridge1 : q11EdgeS001G022082P05AtanRatio = N3.frac (17165572356250000000) (238912583068339097653) := rfl
  have hInt2 : 0 < (238912583068339097653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78998544827 : Int)-1) * 238912583068339097653 < (17165572356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107510439891088106621 rfl
  have hInt4 : (17165572356250000000 : Int) * 1099511627776 ≤ (78998544827 : Int) * 238912583068339097653 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131402143177250991031 rfl
  have hBridge5 : (rup q11EdgeS001G022082P05AtanRatio) = N3.frac (78998544827) 1099511627776 := root129_rup_cert (78998544827 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P05AtanUp = N3.frac (78998544827) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78998544827 : Int) * 1099511627776 = (78998544827 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082P05AtanRatio) = q11EdgeS001G022082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082P05AtanH0 : Rat := ((8722799760507058500245982836707319656536400079888612821959192108802035835879191685317129489482885700685550911506284385997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G022082P05AtanH1 : Rat := ((9607233339557075988671204228905415910303763104830400551849891447178826639257959783913727862643227 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G022082P05AtanH2 : Rat := ((19061378490761701698217023730481163793098400881148646043208639550173925437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G022082P05AtanH3 : Rat := ((9006886212948140162086790530013819694015189236335 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G022082P05AtanH4 : Rat := ((3310504271249822784858863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G022082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P05AtanP1 : Rat := ((1560192521156382842569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G022082P05AtanP2 : Rat := ((2434200703072310123802204046347960638519761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G022082P05AtanP3 : Rat := ((3797821731927027202678689025141730526896163530835325501658506009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G022082P05AtanP4 : Rat := ((5925333062837728917391912999143590813970831012302051891940874056265091782605187497121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G022082P05AtanP5 : Rat := ((9244660330000068121074932632828508129660409651635075386714986560080787699996331725180375841086000483743849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G022082P05AtanP6 : Rat := ((14423449907497204472981912615055214280455770676293080521607600917292658662621133167871487709287845360824338265192501181889108081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G022082P05AtanH6_exact : hsum (-q11EdgeS001G022082P05AtanDown ^ 2) 6 0 = q11EdgeS001G022082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39499272413 : Int) * (39499272413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05AtanDown ^ 2) = (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) := pow_two q11EdgeS001G022082P05AtanDown
  have hBridge8 : (q11EdgeS001G022082P05AtanDown ^ 2) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P05AtanDown ^ 2)) = N3.frac (-1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082P05AtanH5_exact : hsum (-q11EdgeS001G022082P05AtanDown ^ 2) 5 1 = q11EdgeS001G022082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39499272413 : Int) * (39499272413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05AtanDown ^ 2) = (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) := pow_two q11EdgeS001G022082P05AtanDown
  have hBridge8 : (q11EdgeS001G022082P05AtanDown ^ 2) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P05AtanDown ^ 2)) = N3.frac (-1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1560192521156382842569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH6)) = q11EdgeS001G022082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P05AtanDown ^ 2) 5 0 q11EdgeS001G022082P05AtanH6 q11EdgeS001G022082P05AtanH5 q11EdgeS001G022082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1644c25b5e802a9d : q11EdgeS001G022082P05AtanH4 = N3.frac (3310504271249822784858863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanH4_exact : hsum (-q11EdgeS001G022082P05AtanDown ^ 2) 4 2 = q11EdgeS001G022082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39499272413 : Int) * (39499272413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05AtanDown ^ 2) = (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) := pow_two q11EdgeS001G022082P05AtanDown
  have hBridge8 : (q11EdgeS001G022082P05AtanDown ^ 2) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P05AtanDown ^ 2)) = N3.frac (-1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P05AtanH4 = N3.frac (3310504271249822784858863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1644c25b5e802a9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1560192521156382842569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1560192521156382842569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH5) = N3.frac (-1560192521156382842569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1560192521156382842569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310504271249822784858863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH5)) = N3.frac (3310504271249822784858863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310504271249822784858863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310504271249822784858863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH5)) = q11EdgeS001G022082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P05AtanDown ^ 2) 4 1 q11EdgeS001G022082P05AtanH5 q11EdgeS001G022082P05AtanH4 q11EdgeS001G022082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5495005b08f73438 : q11EdgeS001G022082P05AtanH3 = N3.frac (9006886212948140162086790530013819694015189236335) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanH3_exact : hsum (-q11EdgeS001G022082P05AtanDown ^ 2) 3 3 = q11EdgeS001G022082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39499272413 : Int) * (39499272413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05AtanDown ^ 2) = (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) := pow_two q11EdgeS001G022082P05AtanDown
  have hBridge8 : (q11EdgeS001G022082P05AtanDown ^ 2) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P05AtanDown ^ 2)) = N3.frac (-1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P05AtanH3 = N3.frac (9006886212948140162086790530013819694015189236335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5495005b08f73438
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P05AtanH4 = N3.frac (3310504271249822784858863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1644c25b5e802a9d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1560192521156382842569 : Int) * (3310504271249822784858863 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5165024005260234899787053202597355729413339047 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH4) = N3.frac (-5165024005260234899787053202597355729413339047) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5165024005260234899787053202597355729413339047 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9006886212948140162086790530013819694015189236335 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH4)) = N3.frac (9006886212948140162086790530013819694015189236335) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9006886212948140162086790530013819694015189236335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9006886212948140162086790530013819694015189236335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH4)) = q11EdgeS001G022082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P05AtanDown ^ 2) 3 2 q11EdgeS001G022082P05AtanH4 q11EdgeS001G022082P05AtanH3 q11EdgeS001G022082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c976436a6f925071 : q11EdgeS001G022082P05AtanH2 = N3.frac (19061378490761701698217023730481163793098400881148646043208639550173925437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanH2_exact : hsum (-q11EdgeS001G022082P05AtanDown ^ 2) 2 4 = q11EdgeS001G022082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39499272413 : Int) * (39499272413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05AtanDown ^ 2) = (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) := pow_two q11EdgeS001G022082P05AtanDown
  have hBridge8 : (q11EdgeS001G022082P05AtanDown ^ 2) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P05AtanDown ^ 2)) = N3.frac (-1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P05AtanH2 = N3.frac (19061378490761701698217023730481163793098400881148646043208639550173925437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c976436a6f925071
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P05AtanH3 = N3.frac (9006886212948140162086790530013819694015189236335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5495005b08f73438
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1560192521156382842569 : Int) * (9006886212948140162086790530013819694015189236335 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-14052476508348224110423903950150152219214637941533097540375519639544615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH3) = N3.frac (-14052476508348224110423903950150152219214637941533097540375519639544615) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-14052476508348224110423903950150152219214637941533097540375519639544615 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19061378490761701698217023730481163793098400881148646043208639550173925437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH3)) = N3.frac (19061378490761701698217023730481163793098400881148646043208639550173925437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19061378490761701698217023730481163793098400881148646043208639550173925437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19061378490761701698217023730481163793098400881148646043208639550173925437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH3)) = q11EdgeS001G022082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P05AtanDown ^ 2) 2 3 q11EdgeS001G022082P05AtanH3 q11EdgeS001G022082P05AtanH2 q11EdgeS001G022082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a25d7d44f0032981 : q11EdgeS001G022082P05AtanH1 = N3.frac (9607233339557075988671204228905415910303763104830400551849891447178826639257959783913727862643227) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanH1_exact : hsum (-q11EdgeS001G022082P05AtanDown ^ 2) 1 5 = q11EdgeS001G022082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39499272413 : Int) * (39499272413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05AtanDown ^ 2) = (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) := pow_two q11EdgeS001G022082P05AtanDown
  have hBridge8 : (q11EdgeS001G022082P05AtanDown ^ 2) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P05AtanDown ^ 2)) = N3.frac (-1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P05AtanH1 = N3.frac (9607233339557075988671204228905415910303763104830400551849891447178826639257959783913727862643227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a25d7d44f0032981
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P05AtanH2 = N3.frac (19061378490761701698217023730481163793098400881148646043208639550173925437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c976436a6f925071
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1560192521156382842569 : Int) * (19061378490761701698217023730481163793098400881148646043208639550173925437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-29739420164217547134460109476743044251407689395903937559612681862828764166414572635183115527653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH2) = N3.frac (-29739420164217547134460109476743044251407689395903937559612681862828764166414572635183115527653) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-29739420164217547134460109476743044251407689395903937559612681862828764166414572635183115527653 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9607233339557075988671204228905415910303763104830400551849891447178826639257959783913727862643227 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH2)) = N3.frac (9607233339557075988671204228905415910303763104830400551849891447178826639257959783913727862643227) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9607233339557075988671204228905415910303763104830400551849891447178826639257959783913727862643227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9607233339557075988671204228905415910303763104830400551849891447178826639257959783913727862643227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH2)) = q11EdgeS001G022082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P05AtanDown ^ 2) 1 4 q11EdgeS001G022082P05AtanH2 q11EdgeS001G022082P05AtanH1 q11EdgeS001G022082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e0a4062c7a04a22c : q11EdgeS001G022082P05AtanH0 = N3.frac (8722799760507058500245982836707319656536400079888612821959192108802035835879191685317129489482885700685550911506284385997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanH0_exact : hsum (-q11EdgeS001G022082P05AtanDown ^ 2) 0 6 = q11EdgeS001G022082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39499272413 : Int) * (39499272413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P05AtanDown ^ 2) = (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) := pow_two q11EdgeS001G022082P05AtanDown
  have hBridge8 : (q11EdgeS001G022082P05AtanDown ^ 2) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P05AtanDown ^ 2)) = N3.frac (-1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P05AtanH0 = N3.frac (8722799760507058500245982836707319656536400079888612821959192108802035835879191685317129489482885700685550911506284385997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e0a4062c7a04a22c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P05AtanH1 = N3.frac (9607233339557075988671204228905415910303763104830400551849891447178826639257959783913727862643227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a25d7d44f0032981
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1560192521156382842569 : Int) * (9607233339557075988671204228905415910303763104830400551849891447178826639257959783913727862643227 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-14989133605381209869017095900528140878082900729804631125021436523495424168029739870098195200393191819726911624155130163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH1) = N3.frac (-14989133605381209869017095900528140878082900729804631125021436523495424168029739870098195200393191819726911624155130163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-14989133605381209869017095900528140878082900729804631125021436523495424168029739870098195200393191819726911624155130163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8722799760507058500245982836707319656536400079888612821959192108802035835879191685317129489482885700685550911506284385997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH1)) = N3.frac (8722799760507058500245982836707319656536400079888612821959192108802035835879191685317129489482885700685550911506284385997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8722799760507058500245982836707319656536400079888612821959192108802035835879191685317129489482885700685550911506284385997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8722799760507058500245982836707319656536400079888612821959192108802035835879191685317129489482885700685550911506284385997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P05AtanDown ^ 2)) * q11EdgeS001G022082P05AtanH1)) = q11EdgeS001G022082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P05AtanDown ^ 2) 0 5 q11EdgeS001G022082P05AtanH1 q11EdgeS001G022082P05AtanH0 q11EdgeS001G022082P05AtanH1_exact hBridge33
theorem q11EdgeS001G022082P05AtanP0_exact : (q11EdgeS001G022082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G022082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_14efe9ba1aa7fc1f : q11EdgeS001G022082P05AtanP1 = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanP1_exact : (q11EdgeS001G022082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G022082P05AtanP1 = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_14efe9ba1aa7fc1f
  have hBridge2 : q11EdgeS001G022082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39499272413 : Int) * (39499272413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P05AtanDown ^ 2) = (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) := pow_two q11EdgeS001G022082P05AtanDown
  have hBridge10 : (q11EdgeS001G022082P05AtanDown ^ 2) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1560192521156382842569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P05AtanP0 * (q11EdgeS001G022082P05AtanDown ^ 2)) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1560192521156382842569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1560192521156382842569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P05AtanP0 * (q11EdgeS001G022082P05AtanDown ^ 2)) = q11EdgeS001G022082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P05AtanDown ^ 2) 0 q11EdgeS001G022082P05AtanP0 q11EdgeS001G022082P05AtanP1 q11EdgeS001G022082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5284bda776e9aa62 : q11EdgeS001G022082P05AtanP2 = N3.frac (2434200703072310123802204046347960638519761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanP2_exact : (q11EdgeS001G022082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G022082P05AtanP2 = N3.frac (2434200703072310123802204046347960638519761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5284bda776e9aa62
  have hBridge2 : q11EdgeS001G022082P05AtanP1 = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_14efe9ba1aa7fc1f
  have hBridge3 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39499272413 : Int) * (39499272413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P05AtanDown ^ 2) = (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) := pow_two q11EdgeS001G022082P05AtanDown
  have hBridge10 : (q11EdgeS001G022082P05AtanDown ^ 2) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1560192521156382842569 : Int) * (1560192521156382842569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2434200703072310123802204046347960638519761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P05AtanP1 * (q11EdgeS001G022082P05AtanDown ^ 2)) = N3.frac (2434200703072310123802204046347960638519761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2434200703072310123802204046347960638519761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2434200703072310123802204046347960638519761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P05AtanP1 * (q11EdgeS001G022082P05AtanDown ^ 2)) = q11EdgeS001G022082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P05AtanDown ^ 2) 1 q11EdgeS001G022082P05AtanP1 q11EdgeS001G022082P05AtanP2 q11EdgeS001G022082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2eab8ad95c6d5880 : q11EdgeS001G022082P05AtanP3 = N3.frac (3797821731927027202678689025141730526896163530835325501658506009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanP3_exact : (q11EdgeS001G022082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G022082P05AtanP3 = N3.frac (3797821731927027202678689025141730526896163530835325501658506009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2eab8ad95c6d5880
  have hBridge2 : q11EdgeS001G022082P05AtanP2 = N3.frac (2434200703072310123802204046347960638519761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5284bda776e9aa62
  have hBridge3 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39499272413 : Int) * (39499272413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P05AtanDown ^ 2) = (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) := pow_two q11EdgeS001G022082P05AtanDown
  have hBridge10 : (q11EdgeS001G022082P05AtanDown ^ 2) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2434200703072310123802204046347960638519761 : Int) * (1560192521156382842569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3797821731927027202678689025141730526896163530835325501658506009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P05AtanP2 * (q11EdgeS001G022082P05AtanDown ^ 2)) = N3.frac (3797821731927027202678689025141730526896163530835325501658506009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3797821731927027202678689025141730526896163530835325501658506009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3797821731927027202678689025141730526896163530835325501658506009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P05AtanP2 * (q11EdgeS001G022082P05AtanDown ^ 2)) = q11EdgeS001G022082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P05AtanDown ^ 2) 2 q11EdgeS001G022082P05AtanP2 q11EdgeS001G022082P05AtanP3 q11EdgeS001G022082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_83cc9146419ef6cc : q11EdgeS001G022082P05AtanP4 = N3.frac (5925333062837728917391912999143590813970831012302051891940874056265091782605187497121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanP4_exact : (q11EdgeS001G022082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G022082P05AtanP4 = N3.frac (5925333062837728917391912999143590813970831012302051891940874056265091782605187497121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_83cc9146419ef6cc
  have hBridge2 : q11EdgeS001G022082P05AtanP3 = N3.frac (3797821731927027202678689025141730526896163530835325501658506009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2eab8ad95c6d5880
  have hBridge3 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39499272413 : Int) * (39499272413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P05AtanDown ^ 2) = (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) := pow_two q11EdgeS001G022082P05AtanDown
  have hBridge10 : (q11EdgeS001G022082P05AtanDown ^ 2) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3797821731927027202678689025141730526896163530835325501658506009 : Int) * (1560192521156382842569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5925333062837728917391912999143590813970831012302051891940874056265091782605187497121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P05AtanP3 * (q11EdgeS001G022082P05AtanDown ^ 2)) = N3.frac (5925333062837728917391912999143590813970831012302051891940874056265091782605187497121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5925333062837728917391912999143590813970831012302051891940874056265091782605187497121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5925333062837728917391912999143590813970831012302051891940874056265091782605187497121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P05AtanP3 * (q11EdgeS001G022082P05AtanDown ^ 2)) = q11EdgeS001G022082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P05AtanDown ^ 2) 3 q11EdgeS001G022082P05AtanP3 q11EdgeS001G022082P05AtanP4 q11EdgeS001G022082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d5fd39efcc5fa60 : q11EdgeS001G022082P05AtanP5 = N3.frac (9244660330000068121074932632828508129660409651635075386714986560080787699996331725180375841086000483743849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanP5_exact : (q11EdgeS001G022082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G022082P05AtanP5 = N3.frac (9244660330000068121074932632828508129660409651635075386714986560080787699996331725180375841086000483743849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9d5fd39efcc5fa60
  have hBridge2 : q11EdgeS001G022082P05AtanP4 = N3.frac (5925333062837728917391912999143590813970831012302051891940874056265091782605187497121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_83cc9146419ef6cc
  have hBridge3 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39499272413 : Int) * (39499272413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P05AtanDown ^ 2) = (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) := pow_two q11EdgeS001G022082P05AtanDown
  have hBridge10 : (q11EdgeS001G022082P05AtanDown ^ 2) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5925333062837728917391912999143590813970831012302051891940874056265091782605187497121 : Int) * (1560192521156382842569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (9244660330000068121074932632828508129660409651635075386714986560080787699996331725180375841086000483743849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P05AtanP4 * (q11EdgeS001G022082P05AtanDown ^ 2)) = N3.frac (9244660330000068121074932632828508129660409651635075386714986560080787699996331725180375841086000483743849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9244660330000068121074932632828508129660409651635075386714986560080787699996331725180375841086000483743849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (9244660330000068121074932632828508129660409651635075386714986560080787699996331725180375841086000483743849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P05AtanP4 * (q11EdgeS001G022082P05AtanDown ^ 2)) = q11EdgeS001G022082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P05AtanDown ^ 2) 4 q11EdgeS001G022082P05AtanP4 q11EdgeS001G022082P05AtanP5 q11EdgeS001G022082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4f99d6741e4352b1 : q11EdgeS001G022082P05AtanP6 = N3.frac (14423449907497204472981912615055214280455770676293080521607600917292658662621133167871487709287845360824338265192501181889108081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanP6_exact : (q11EdgeS001G022082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G022082P05AtanP6 = N3.frac (14423449907497204472981912615055214280455770676293080521607600917292658662621133167871487709287845360824338265192501181889108081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4f99d6741e4352b1
  have hBridge2 : q11EdgeS001G022082P05AtanP5 = N3.frac (9244660330000068121074932632828508129660409651635075386714986560080787699996331725180375841086000483743849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9d5fd39efcc5fa60
  have hBridge3 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39499272413 : Int) * (39499272413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1560192521156382842569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P05AtanDown ^ 2) = (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanDown) := pow_two q11EdgeS001G022082P05AtanDown
  have hBridge10 : (q11EdgeS001G022082P05AtanDown ^ 2) = N3.frac (1560192521156382842569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9244660330000068121074932632828508129660409651635075386714986560080787699996331725180375841086000483743849 : Int) * (1560192521156382842569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (14423449907497204472981912615055214280455770676293080521607600917292658662621133167871487709287845360824338265192501181889108081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P05AtanP5 * (q11EdgeS001G022082P05AtanDown ^ 2)) = N3.frac (14423449907497204472981912615055214280455770676293080521607600917292658662621133167871487709287845360824338265192501181889108081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14423449907497204472981912615055214280455770676293080521607600917292658662621133167871487709287845360824338265192501181889108081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (14423449907497204472981912615055214280455770676293080521607600917292658662621133167871487709287845360824338265192501181889108081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P05AtanP5 * (q11EdgeS001G022082P05AtanDown ^ 2)) = q11EdgeS001G022082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P05AtanDown ^ 2) 5 q11EdgeS001G022082P05AtanP5 q11EdgeS001G022082P05AtanP6 q11EdgeS001G022082P05AtanP5_exact hBridge19
def q11EdgeS001G022082P05AtanSeries : QI := ⟨((1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147 : Rat) / (45045 * 2 ^ 507)), ((1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G022082P05AtanShifted : QI := ⟨((1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147 : Rat) / (45045 * 2 ^ 507)), ((1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G022082P05AtanPositive : QI := ⟨((539643097053043917890619916531322645523250345131028258861608938799856993288897839751604283415371190750609862428081807604693482227962339118515601167405243726857389397757471 : Rat) / (859165191650390625 * 2 ^ 507)), ((539643097053371397700388760949287729367756403985857774827797313941731963590801800906915997866467294019339198684993493080911888450812955194269682939632445415037469763056097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G022082P05AtanValue : QI := ⟨((412061449611 : Rat) / 274877906944), ((824122899223 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3e7a13115f458982 : q11EdgeS001G022082P05AtanSeries.lo = N3.frac (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08b4d4b38271dff0 : q11EdgeS001G022082P05AtanSeries.hi = N3.frac (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanSeries_exact : atser q11EdgeS001G022082P05AtanRatio = q11EdgeS001G022082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082P05AtanRatio q11EdgeS001G022082P05AtanDown q11EdgeS001G022082P05AtanUp q11EdgeS001G022082P05AtanH0 q11EdgeS001G022082P05AtanP6 q11EdgeS001G022082P05AtanSeries
    q11EdgeS001G022082P05AtanDown_exact q11EdgeS001G022082P05AtanUp_exact q11EdgeS001G022082P05AtanH0_exact q11EdgeS001G022082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P05AtanDown = N3.frac (39499272413) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G022082P05AtanUp = N3.frac (78998544827) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082P05AtanH0 = N3.frac (8722799760507058500245982836707319656536400079888612821959192108802035835879191685317129489482885700685550911506284385997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e0a4062c7a04a22c
  have hBridge7 : q11EdgeS001G022082P05AtanP6 = N3.frac (14423449907497204472981912615055214280455770676293080521607600917292658662621133167871487709287845360824338265192501181889108081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4f99d6741e4352b1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (39499272413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39499272413 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (39499272413 : Int) * (8722799760507058500245982836707319656536400079888612821959192108802035835879191685317129489482885700685550911506284385997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (344544243944319462710543303576024915064600862805875280551250797474971548570380351736585870000280120792720956306567183123943945600761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanH0) = N3.frac (344544243944319462710543303576024915064600862805875280551250797474971548570380351736585870000280120792720956306567183123943945600761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39499272413 : Int) * (14423449907497204472981912615055214280455770676293080521607600917292658662621133167871487709287845360824338265192501181889108081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (569715777031491730514274664803827113899810267740757628549922761323531406959896399608505552404741954137018815377298440068262342049018669453 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanP6) = N3.frac (569715777031491730514274664803827113899810267740757628549922761323531406959896399608505552404741954137018815377298440068262342049018669453) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (569715777031491730514274664803827113899810267740757628549922761323531406959896399608505552404741954137018815377298440068262342049018669453 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (569715777031491730514274664803827113899810267740757628549922761323531406959896399608505552404741954137018815377298440068262342049018669453 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanP6) / (13 : Rat)) = N3.frac (569715777031491730514274664803827113899810267740757628549922761323531406959896399608505552404741954137018815377298440068262342049018669453) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((344544243944319462710543303576024915064600862805875280551250797474971548570380351736585870000280120792720956306567183123943945600761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (569715777031491730514274664803827113899810267740757628549922761323531406959896399608505552404741954137018815377298440068262342049018669453 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanH0) - ((q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanP6) / (13 : Rat))) = N3.frac (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((344544243944319462710543303576024915064600862805875280551250797474971548570380351736585870000280120792720956306567183123943945600761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (569715777031491730514274664803827113899810267740757628549922761323531406959896399608505552404741954137018815377298440068262342049018669453 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1353717405637641682835960325004302278059110382192928705329320138620005341814780538215718198186255713973112338960852306110642225296041093664907397372114904437 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanH0) + ((q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanP6) / (13 : Rat))) = N3.frac (1353717405637641682835960325004302278059110382192928705329320138620005341814780538215718198186255713973112338960852306110642225296041093664907397372114904437) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((78998544827 : Int) * 549755813888 - (39499272413 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G022082P05AtanUp - q11EdgeS001G022082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1353717405637641682835960325004302278059110382192928705329320138620005341814780538215718198186255713973112338960852306110642225296041093664907397372114904437 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanH0) + ((q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P05AtanUp - q11EdgeS001G022082P05AtanDown)) = N3.frac (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082P05AtanSeries.lo = N3.frac (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e7a13115f458982
  have hBridge52 : q11EdgeS001G022082P05AtanSeries.hi = N3.frac (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08b4d4b38271dff0
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanH0) - ((q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanP6) / (13 : Rat))) = q11EdgeS001G022082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanH0) + ((q11EdgeS001G022082P05AtanDown * q11EdgeS001G022082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P05AtanUp - q11EdgeS001G022082P05AtanDown)) = q11EdgeS001G022082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a68c79b4cfaff688 : q11EdgeS001G022082P05AtanShifted.lo = N3.frac (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f97a53a297546234 : q11EdgeS001G022082P05AtanShifted.hi = N3.frac (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanShifted_exact : atanS q11EdgeS001G022082P05AtanReduced = q11EdgeS001G022082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082P05AtanReduced q11EdgeS001G022082P05AtanRatio q11EdgeS001G022082P05AtanIndex q11EdgeS001G022082P05AtanSeries q11EdgeS001G022082P05AtanShifted
    q11EdgeS001G022082P05AtanIndex_exact q11EdgeS001G022082P05AtanRatio_exact q11EdgeS001G022082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P05AtanSeries.lo = N3.frac (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e7a13115f458982
  have hBridge5 : q11EdgeS001G022082P05AtanSeries.hi = N3.frac (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08b4d4b38271dff0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082P05AtanSeries.lo) = N3.frac (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082P05AtanSeries.hi) = N3.frac (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082P05AtanShifted.lo = N3.frac (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a68c79b4cfaff688
  have hBridge17 : q11EdgeS001G022082P05AtanShifted.hi = N3.frac (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f97a53a297546234
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082P05AtanSeries.lo) = q11EdgeS001G022082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082P05AtanSeries.hi) = q11EdgeS001G022082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_23ba663e75ed8bda : q11EdgeS001G022082P05AtanPositive.lo = N3.frac (539643097053043917890619916531322645523250345131028258861608938799856993288897839751604283415371190750609862428081807604693482227962339118515601167405243726857389397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba3264866d27e9f9 : q11EdgeS001G022082P05AtanPositive.hi = N3.frac (539643097053371397700388760949287729367756403985857774827797313941731963590801800906915997866467294019339198684993493080911888450812955194269682939632445415037469763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P05AtanPositive_exact : atanP q11EdgeS001G022082P05AtanMagnitude = q11EdgeS001G022082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082P05AtanMagnitude q11EdgeS001G022082P05AtanReduced q11EdgeS001G022082P05AtanShifted q11EdgeS001G022082P05AtanPositive
    q11EdgeS001G022082P05AtanReduced_exact q11EdgeS001G022082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P05AtanMagnitude = N3.frac (238912583068339097653) (17165572356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17165572356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17165572356249999999 rfl
  have hInt7 : (1 : Int) * 17165572356250000000 < (238912583068339097653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221747010712089097652 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082P05AtanShifted.lo = N3.frac (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a68c79b4cfaff688
  have hBridge24 : q11EdgeS001G022082P05AtanShifted.hi = N3.frac (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f97a53a297546234
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1353717405654807108061666363830301307260286307027211615892838647591007627611451054570104958728042724277371982007836486300139754755065196944262077646971086197 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (539643097053043917890619916531322645523250345131028258861608938799856993288897839751604283415371190750609862428081807604693482227962339118515601167405243726857389397757471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P05AtanShifted.hi) = N3.frac (539643097053043917890619916531322645523250345131028258861608938799856993288897839751604283415371190750609862428081807604693482227962339118515601167405243726857389397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1353717405637637734705625496766609814135683291671029379644164695169639490850044566143067966104206427029634174099110136570251660617851420606876997672735595147 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (539643097053371397700388760949287729367756403985857774827797313941731963590801800906915997866467294019339198684993493080911888450812955194269682939632445415037469763056097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P05AtanShifted.lo) = N3.frac (539643097053371397700388760949287729367756403985857774827797313941731963590801800906915997866467294019339198684993493080911888450812955194269682939632445415037469763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082P05AtanPositive.lo = N3.frac (539643097053043917890619916531322645523250345131028258861608938799856993288897839751604283415371190750609862428081807604693482227962339118515601167405243726857389397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23ba663e75ed8bda
  have hBridge46 : q11EdgeS001G022082P05AtanPositive.hi = N3.frac (539643097053371397700388760949287729367756403985857774827797313941731963590801800906915997866467294019339198684993493080911888450812955194269682939632445415037469763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba3264866d27e9f9
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (539643097053043917890619916531322645523250345131028258861608938799856993288897839751604283415371190750609862428081807604693482227962339118515601167405243726857389397757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (539643097053043917890619916531322645523250345131028258861608938799856993288897839751604283415371190750609862428081807604693482227962339118515601167405243726857389397757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P05AtanShifted.hi) = q11EdgeS001G022082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (539643097053371397700388760949287729367756403985857774827797313941731963590801800906915997866467294019339198684993493080911888450812955194269682939632445415037469763056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (539643097053371397700388760949287729367756403985857774827797313941731963590801800906915997866467294019339198684993493080911888450812955194269682939632445415037469763056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P05AtanShifted.lo) = q11EdgeS001G022082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082P05AtanValue_exact : atanI q11EdgeS001G022082P05AtanArgument = q11EdgeS001G022082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082P05AtanArgument q11EdgeS001G022082P05AtanMagnitude q11EdgeS001G022082P05AtanPositive q11EdgeS001G022082P05AtanValue
    q11EdgeS001G022082P05AtanMagnitude_exact q11EdgeS001G022082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P05AtanArgument = N3.frac (238912583068339097653) (17165572356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17165572356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17165572356249999999 rfl
  have hInt7 : (0 : Int) * 17165572356250000000 ≤ (238912583068339097653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238912583068339097653 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P05AtanPositive.lo = N3.frac (539643097053043917890619916531322645523250345131028258861608938799856993288897839751604283415371190750609862428081807604693482227962339118515601167405243726857389397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23ba663e75ed8bda
  have hBridge10 : q11EdgeS001G022082P05AtanPositive.hi = N3.frac (539643097053371397700388760949287729367756403985857774827797313941731963590801800906915997866467294019339198684993493080911888450812955194269682939632445415037469763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba3264866d27e9f9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1648245798444 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (539643097053043917890619916531322645523250345131028258861608938799856993288897839751604283415371190750609862428081807604693482227962339118515601167405243726857389397757471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1759772655394253962958164425731837213148635114182649660611808479036593580619506067331879036992236663512820280727957785584141149262688118078002392145742201263275114496 rfl
  have hInt13 : (539643097053043917890619916531322645523250345131028258861608938799856993288897839751604283415371190750609862428081807604693482227962339118515601167405243726857389397757471 : Int) * 1099511627776 < ((1648245798444 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 359983298656743313106252202708619199343447595905925498605893244822112630542768416931229790456950197116026161707370501042727578263903001789633834901083054257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G022082P05AtanPositive.lo) = N3.frac (1648245798444) 1099511627776 := root129_rdn_cert (1648245798444 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1648245798446 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (539643097053371397700388760949287729367756403985857774827797313941731963590801800906915997866467294019339198684993493080911888450812955194269682939632445415037469763056097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 84560045973639181028432696557646824611983048036231885590292495969851356288287874749061954236669884996066925267061936161110072900774268107562175252287210190240871350271 rfl
  have hInt17 : (539643097053371397700388760949287729367756403985857774827797313941731963590801800906915997866467294019339198684993493080911888450812955194269682939632445415037469763056097 : Int) * 1099511627776 ≤ (1648245798446 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 359900498383425068179186728176487284356048761493003449369963564134621815780060748562548060381750519467693607602384167064352052332151490209644350728222912789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G022082P05AtanPositive.hi) = N3.frac (1648245798446) 1099511627776 := root129_rup_cert (1648245798446 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082P05AtanValue.lo = N3.frac (412061449611) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G022082P05AtanValue.hi = N3.frac (824122899223) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1648245798444 : Int) * 274877906944 = (412061449611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082P05AtanPositive.lo) = q11EdgeS001G022082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1648245798446 : Int) * 549755813888 = (824122899223 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082P05AtanPositive.hi) = q11EdgeS001G022082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082P05 : EV := ⟨⟨((-783949861859 : Rat) / 1099511627776), ((-24498433183 : Rat) / 34359738368)⟩, ⟨((934400365523 : Rat) / 2199023255552), ((934400365525 : Rat) / 2199023255552)⟩, ⟨((412061449611 : Rat) / 274877906944), ((824122899223 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G022082P05AtU_exact : edge q11EdgeS001G022082P05U q11EdgeS001G022082Y = q11EdgeS001G022082P05 := by
  refine q11Edge082_exact q11EdgeS001G022082P05U q11EdgeS001G022082Y q11EdgeS001G022082P05LogArgument q11EdgeS001G022082P05AtanArgument q11EdgeS001G022082P05LogValue q11EdgeS001G022082P05AtanValue q11EdgeS001G022082P05
    q11EdgeS001G022082P05LogArgument_exact q11EdgeS001G022082P05AtanArgument_exact q11EdgeS001G022082P05LogValue_exact q11EdgeS001G022082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P05U = N3.frac (238912583068339097653) (156609604888471422500) := rfl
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
  have hInt18 : (0 : Int) * 156609604888471422500 ≤ (238912583068339097653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238912583068339097653 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082P05LogValue.lo = N3.frac (934400365523) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G022082P05LogValue.hi = N3.frac (934400365525) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (934400365523 : Int) * (2199023255552 : Int) = (934400365523 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.lo) = N3.frac (934400365523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (934400365525 : Int) * (2199023255552 : Int) = (934400365525 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.hi) = N3.frac (934400365525) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082P05AtanValue.lo = N3.frac (412061449611) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G022082P05AtanValue.hi = N3.frac (824122899223) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((934400365523 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1264622890029 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1264622890029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (238912583068339097653 : Int) * (-1264622890029 : Int) * (344388163192558841378866462720000 : Int) = (-302134321264176522082910911001937 : Int) * 156609604888471422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.lo) - (1 : Rat))) = N3.frac (-302134321264176522082910911001937) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538106504988373189654478848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (412061449611 : Int) * (538106504988373189654478848 : Int) = (88415882856486048948984375 : Int) * 62643841955388569 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082P05AtanValue.lo) = N3.frac (88415882856486048948984375) (538106504988373189654478848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538106504988373189654478848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-302134321264176522082910911001937 : Int) * 538106504988373189654478848 + (88415882856486048948984375 : Int) * 344388163192558841378866462720000) * (344388163192558841378866462720000 : Int) = (-245548156236025450755560911001937 : Int) * 344388163192558841378866462720000 * 538106504988373189654478848 := rfl
  have hBridge57 : ((q11EdgeS001G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P05AtanValue.lo)) = N3.frac (-245548156236025450755560911001937) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((934400365525 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1264622890027 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1264622890027) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156609604888471422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (238912583068339097653 : Int) * (-1264622890027 : Int) * (344388163192558841378866462720000 : Int) = (-302134321263698696916774232806631 : Int) * 156609604888471422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.hi) - (1 : Rat))) = N3.frac (-302134321263698696916774232806631) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076213009976746379308957696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (824122899223 : Int) * (1076213009976746379308957696 : Int) = (176831765713186667552421875 : Int) * 62643841955388569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082P05AtanValue.hi) = N3.frac (176831765713186667552421875) (1076213009976746379308957696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076213009976746379308957696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-302134321263698696916774232806631 : Int) * 1076213009976746379308957696 + (176831765713186667552421875 : Int) * 344388163192558841378866462720000) * (344388163192558841378866462720000 : Int) = (-245548156235478963299999232806631 : Int) * 344388163192558841378866462720000 * 1076213009976746379308957696 := rfl
  have hBridge77 : ((q11EdgeS001G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P05AtanValue.hi)) = N3.frac (-245548156235478963299999232806631) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344388163192558841378866462720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-783949861859 : Int) * 344388163192558841378866462720000 ≤ (-245548156236025450755560911001937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213343502880550191694755437477888 rfl
  have hInt80 : (-245548156236025450755560911001937 : Int) * 1099511627776 < ((-783949861859 : Int)+1) * 344388163192558841378866462720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131044660312008649684111025242111 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P05AtanValue.lo))) = N3.frac (-783949861859) 1099511627776 := root129_rdn_cert (-783949861859 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344388163192558841378866462720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-783949861856 : Int)-1) * 344388163192558841378866462720000 < (-245548156235478963299999232806631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125436488319217765824208614457343 rfl
  have hInt84 : (-245548156235478963299999232806631 : Int) * 1099511627776 ≤ (-783949861856 : Int) * 344388163192558841378866462720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218951674873341075554657848262656 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P05AtanValue.hi))) = N3.frac (-783949861856) 1099511627776 := root129_rup_cert (-783949861856 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082P05.g.lo = N3.frac (-783949861859) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-783949861859 : Int) * 1099511627776 = (-783949861859 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P05AtanValue.lo))) = q11EdgeS001G022082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082P05.g.hi = N3.frac (-24498433183) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-783949861856 : Int) * 34359738368 = (-24498433183 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P05AtanValue.hi))) = q11EdgeS001G022082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082P05.l.lo = N3.frac (934400365523) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (934400365523 : Int) * 2199023255552 = (934400365523 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.lo) = q11EdgeS001G022082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082P05.l.hi = N3.frac (934400365525) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (934400365525 : Int) * 2199023255552 = (934400365525 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P05LogValue.hi) = q11EdgeS001G022082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082P05.a.lo = N3.frac (412061449611) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (412061449611 : Int) * 274877906944 = (412061449611 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G022082P05AtanValue.lo = q11EdgeS001G022082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082P05.a.hi = N3.frac (824122899223) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (824122899223 : Int) * 549755813888 = (824122899223 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G022082P05AtanValue.hi = q11EdgeS001G022082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082P05_exact : edge (q11EdgeS001G022082X - pinnedEdge 5) q11EdgeS001G022082Y = q11EdgeS001G022082P05 := by
  rw [q11EdgeS001G022082P05U_exact]
  exact q11EdgeS001G022082P05AtU_exact

end Li2Lean.P0.Q11Data
end
