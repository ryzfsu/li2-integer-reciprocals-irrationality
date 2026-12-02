/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G036.Coordinates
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
def q11EdgeS003G036082P07U : Rat := ((11867543658761876003 : Rat) / 10272312747991000625)
def q11EdgeS003G036082P07LogArgument : Rat := ((166787041899255995450634322054447256009 : Rat) / 105520409192538422714927015988750390625)
def q11EdgeS003G036082P07AtanArgument : Rat := ((11867543658761876003 : Rat) / 5093962053906250000)
theorem q11EdgeS003G036082P07U_exact : q11EdgeS003G036082X - pinnedEdge 7 = q11EdgeS003G036082P07U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10272312747991000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 32 - (36 : Int) * 82178501983928005000) * (10272312747991000625 : Int) = (11867543658761876003 : Int) * 82178501983928005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G036082X - pinnedEdge 7) = N3.frac (11867543658761876003) (10272312747991000625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082P07U = N3.frac (11867543658761876003) (10272312747991000625) := rfl
  have hInt9 : (10272312747991000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10272312747991000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11867543658761876003 : Int) * 10272312747991000625 = (11867543658761876003 : Int) * 10272312747991000625 := rfl
  have hBridge12 : (q11EdgeS003G036082X - pinnedEdge 7) = q11EdgeS003G036082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082P07LogArgument_exact : q11EdgeS003G036082P07U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082P07LogArgument := by
  have hBridge1 : q11EdgeS003G036082P07U = N3.frac (11867543658761876003) (10272312747991000625) := rfl
  have hInt2 : (10272312747991000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (10272312747991000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (105520409192538422714927015988750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11867543658761876003 : Int) * (11867543658761876003 : Int) * (105520409192538422714927015988750390625 : Int) = (140838592492619214419750532991947256009 : Int) * 10272312747991000625 * 10272312747991000625 := rfl
  have hBridge6 : (q11EdgeS003G036082P07U * q11EdgeS003G036082P07U) = N3.frac (140838592492619214419750532991947256009) (105520409192538422714927015988750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07U ^ 2) = (q11EdgeS003G036082P07U * q11EdgeS003G036082P07U) := pow_two q11EdgeS003G036082P07U
  have hBridge8 : (q11EdgeS003G036082P07U ^ 2) = N3.frac (140838592492619214419750532991947256009) (105520409192538422714927015988750390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt10 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8150339286250000 : Int) * (8150339286250000 : Int) * (270132247532898362150213160931201 : Int) = (66428030480990159439062500000000 : Int) * 16435700396785601 * 16435700396785601 := rfl
  have hBridge14 : (q11EdgeS003G036082Y * q11EdgeS003G036082Y) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G036082Y ^ 2) = (q11EdgeS003G036082Y * q11EdgeS003G036082Y) := pow_two q11EdgeS003G036082Y
  have hBridge16 : (q11EdgeS003G036082Y ^ 2) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := hBridge15.trans hBridge14
  have hInt17 : (105520409192538422714927015988750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105520409192538422714927015988750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((140838592492619214419750532991947256009 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 105520409192538422714927015988750390625) * (105520409192538422714927015988750390625 : Int) = (166787041899255995450634322054447256009 : Int) * 105520409192538422714927015988750390625 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082P07U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (166787041899255995450634322054447256009) (105520409192538422714927015988750390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082P07LogArgument = N3.frac (166787041899255995450634322054447256009) (105520409192538422714927015988750390625) := rfl
  have hInt23 : (105520409192538422714927015988750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (105520409192538422714927015988750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166787041899255995450634322054447256009 : Int) * 105520409192538422714927015988750390625 = (166787041899255995450634322054447256009 : Int) * 105520409192538422714927015988750390625 := rfl
  have hBridge26 : ((q11EdgeS003G036082P07U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082P07AtanArgument_exact : q11EdgeS003G036082P07U / q11EdgeS003G036082Y = q11EdgeS003G036082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G036082P07U = N3.frac (11867543658761876003) (10272312747991000625) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (10272312747991000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5093962053906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11867543658761876003 : Int) * 16435700396785601 * (5093962053906250000 : Int) = (11867543658761876003 : Int) * 10272312747991000625 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082P07U / q11EdgeS003G036082Y) = N3.frac (11867543658761876003) (5093962053906250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082P07AtanArgument = N3.frac (11867543658761876003) (5093962053906250000) := rfl
  have hInt10 : (5093962053906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5093962053906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11867543658761876003 : Int) * 5093962053906250000 = (11867543658761876003 : Int) * 5093962053906250000 := rfl
  have hBridge13 : (q11EdgeS003G036082P07U / q11EdgeS003G036082Y) = q11EdgeS003G036082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082P07LogK : Int := 1
def q11EdgeS003G036082P07LogDown : Rat := ((434475883229 : Rat) / 549755813888)
def q11EdgeS003G036082P07LogUp : Rat := ((868951766459 : Rat) / 1099511627776)
def q11EdgeS003G036082P07LogY : Rat := ((-115279930659 : Rat) / 984231697117)
theorem q11EdgeS003G036082P07LogK_exact : logRed q11EdgeS003G036082P07LogArgument = q11EdgeS003G036082P07LogK := by
  have hBridge1 : q11EdgeS003G036082P07LogArgument = N3.frac (166787041899255995450634322054447256009) (105520409192538422714927015988750390625) := rfl
  have hInt2 : (105520409192538422714927015988750390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (34831195621573361103012212674017212889 : Int) * 166787041899255995450634322054447256009 + (-55054677365175843956778832380702003296 : Int) * 105520409192538422714927015988750390625 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082P07LogArgument.num = (166787041899255995450634322054447256009 : Int) ∧ q11EdgeS003G036082P07LogArgument.den = (105520409192538422714927015988750390625 : Nat) := N3.canonical hInt2 (34831195621573361103012212674017212889) (-55054677365175843956778832380702003296) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 166787041899255995450634322054447256009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (166787041899255995450634322054447256009 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 166787041899255995450634322054447256009 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 105520409192538422714927015988750390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (105520409192538422714927015988750390625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 105520409192538422714927015988750390625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (105520409192538422714927015988750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105520409192538422714927015988750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166787041899255995450634322054447256009 : Int) * 1 * (105520409192538422714927015988750390625 : Int) = (166787041899255995450634322054447256009 : Int) * 105520409192538422714927015988750390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082P07LogArgument / pow2z (0 : Int)) = N3.frac (166787041899255995450634322054447256009) (105520409192538422714927015988750390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (105520409192538422714927015988750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105520409192538422714927015988750390624 rfl
  have hInt41 : (4 : Int) * 105520409192538422714927015988750390625 < (166787041899255995450634322054447256009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78279488927614295492194902208340205526 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G036082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (126 : Int) - 126 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G036082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 166787041899255995450634322054447256009 : Int) - (Nat.log2 105520409192538422714927015988750390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G036082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G036082P07LogDown_exact : rdn (q11EdgeS003G036082P07LogArgument / pow2z q11EdgeS003G036082P07LogK) = q11EdgeS003G036082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G036082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P07LogArgument = N3.frac (166787041899255995450634322054447256009) (105520409192538422714927015988750390625) := rfl
  have hInt10 : (105520409192538422714927015988750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211040818385076845429854031977500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166787041899255995450634322054447256009 : Int) * 1 * (211040818385076845429854031977500781250 : Int) = (166787041899255995450634322054447256009 : Int) * 105520409192538422714927015988750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P07LogArgument / pow2z q11EdgeS003G036082P07LogK) = N3.frac (166787041899255995450634322054447256009) (211040818385076845429854031977500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (211040818385076845429854031977500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (868951766458 : Int) * 211040818385076845429854031977500781250 ≤ (166787041899255995450634322054447256009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140386458908308677876596175129641993484 rfl
  have hInt18 : (166787041899255995450634322054447256009 : Int) * 1099511627776 < ((868951766458 : Int)+1) * 211040818385076845429854031977500781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70654359476768167553257856847858787765 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082P07LogArgument / pow2z q11EdgeS003G036082P07LogK)) = N3.frac (868951766458) 1099511627776 := root129_rdn_cert (868951766458 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P07LogDown = N3.frac (434475883229) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868951766458 : Int) * 549755813888 = (434475883229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082P07LogArgument / pow2z q11EdgeS003G036082P07LogK)) = q11EdgeS003G036082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P07LogUp_exact : rup (q11EdgeS003G036082P07LogArgument / pow2z q11EdgeS003G036082P07LogK) = q11EdgeS003G036082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G036082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P07LogArgument = N3.frac (166787041899255995450634322054447256009) (105520409192538422714927015988750390625) := rfl
  have hInt10 : (105520409192538422714927015988750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211040818385076845429854031977500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166787041899255995450634322054447256009 : Int) * 1 * (211040818385076845429854031977500781250 : Int) = (166787041899255995450634322054447256009 : Int) * 105520409192538422714927015988750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P07LogArgument / pow2z q11EdgeS003G036082P07LogK) = N3.frac (166787041899255995450634322054447256009) (211040818385076845429854031977500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (211040818385076845429854031977500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((868951766459 : Int)-1) * 211040818385076845429854031977500781250 < (166787041899255995450634322054447256009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140386458908308677876596175129641993483 rfl
  have hInt18 : (166787041899255995450634322054447256009 : Int) * 1099511627776 ≤ (868951766459 : Int) * 211040818385076845429854031977500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70654359476768167553257856847858787766 rfl
  have hBridge19 : (rup (q11EdgeS003G036082P07LogArgument / pow2z q11EdgeS003G036082P07LogK)) = N3.frac (868951766459) 1099511627776 := root129_rup_cert (868951766459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P07LogUp = N3.frac (868951766459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868951766459 : Int) * 1099511627776 = (868951766459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082P07LogArgument / pow2z q11EdgeS003G036082P07LogK)) = q11EdgeS003G036082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P07LogY_exact : logCoordinate q11EdgeS003G036082P07LogDown = q11EdgeS003G036082P07LogY := by
  have hBridge1 : q11EdgeS003G036082P07LogDown = N3.frac (434475883229) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((434475883229 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-115279930659 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082P07LogDown - (1 : Rat)) = N3.frac (-115279930659) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((434475883229 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (984231697117 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082P07LogDown + (1 : Rat)) = N3.frac (984231697117) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-115279930659 : Int) * 549755813888 * (984231697117 : Int) = (-115279930659 : Int) * 549755813888 * (984231697117 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082P07LogDown - (1 : Rat)) / (q11EdgeS003G036082P07LogDown + (1 : Rat))) = N3.frac (-115279930659) (984231697117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082P07LogDown = ((q11EdgeS003G036082P07LogDown - (1 : Rat)) / (q11EdgeS003G036082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082P07LogDown = N3.frac (-115279930659) (984231697117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt23 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-115279930659 : Int) * 984231697117 = (-115279930659 : Int) * 984231697117 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082P07LogDown = q11EdgeS003G036082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082P07LogH0 : Rat := ((329937814706438281890466228069819747303731385984782985939551345226030876478268514444376282872938653572119281224566515240428 : Rat) / 328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865)
def q11EdgeS003G036082P07LogH1 : Rat := ((341849354770640915160270659669887016964743531374073642150881852453688288332598439185628073351618369 : Rat) / 1017093228724284906207439931853344145049888479789970642715978811994539403323607629880911094840736355)
def q11EdgeS003G036082P07LogH2 : Rat := ((70689554417441853381860764949217518469173060993080679344345705197390785888 : Rat) / 349981278727448417428462993569126912532152653301509672165315965074357671065)
def q11EdgeS003G036082P07LogH3 : Rat := ((10433810645151987524538195624834501924420123810535 : Rat) / 72257031312654935642953206414943587140023287319517)
def q11EdgeS003G036082P07LogH4 : Rat := ((10775437531422604920797108 : Rat) / 95902491327371192585057211)
def q11EdgeS003G036082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P07LogP1 : Rat := ((13289462412743848174281 : Rat) / 968712033609810026111689)
def q11EdgeS003G036082P07LogP2 : Rat := ((176609811219731542449237659357925176949866961 : Rat) / 938403004060453709648742940453812820000302432721)
def q11EdgeS003G036082P07LogP3 : Rat := ((2347049447926409091745835669665820177417368224192532335205691830041 : Rat) / 909042282408956928385618165114615357226370528055869278351470039154175769)
def q11EdgeS003G036082P07LogP4 : Rat := ((31191025419069213413678630973692225138704853603730208379116144136762173287267515599375521 : Rat) / 880600198029683901478302971301596662380855826657983240446734902159774375171954657905550731463841)
def q11EdgeS003G036082P07LogP5 : Rat := ((414511959921658246999415270292641392079304137339765364585239542241968321389155112120960326624250820719573175401 : Rat) / 853048008630536516302858620969513097598487563211437483714296054671242278237543763608572035657759921983849953916330937449)
def q11EdgeS003G036082P07LogP6 : Rat := ((5508641111011661702813905551353420015515000292380138162480131013268372984293648800370309129880518322204800916066742880415615630061681 : Rat) / 826357871207285803005991594867485096291851208855105800541600935173169948776376363366243408365331298551905989242554314221287412110340149746741361)
theorem q11EdgeS003G036082P07LogH6_exact : hsum (q11EdgeS003G036082P07LogY ^ 2) 6 0 = q11EdgeS003G036082P07LogH6 := by
  have hBridge1 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt2 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge6 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge8 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082P07LogH5_exact : hsum (q11EdgeS003G036082P07LogY ^ 2) 5 1 = q11EdgeS003G036082P07LogH5 := by
  have hBridge1 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt2 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge6 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge8 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13289462412743848174281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 968712033609810026111689 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH6)) = q11EdgeS003G036082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P07LogY ^ 2) 5 0 q11EdgeS003G036082P07LogH6 q11EdgeS003G036082P07LogH5 q11EdgeS003G036082P07LogH6_exact hBridge32
theorem q11EdgeS003G036082P07LogH4_exact : hsum (q11EdgeS003G036082P07LogY ^ 2) 4 2 = q11EdgeS003G036082P07LogH4 := by
  have hBridge1 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt2 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge6 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge8 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P07LogH4 = N3.frac (10775437531422604920797108) (95902491327371192585057211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10655832369707910287228579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13289462412743848174281 : Int) * (1 : Int) * (10655832369707910287228579 : Int) = (13289462412743848174281 : Int) * 968712033609810026111689 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH5) = N3.frac (13289462412743848174281) (10655832369707910287228579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10655832369707910287228579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95902491327371192585057211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10655832369707910287228579 + (13289462412743848174281 : Int) * 9) * (95902491327371192585057211 : Int) = (10775437531422604920797108 : Int) * 9 * 10655832369707910287228579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH5)) = N3.frac (10775437531422604920797108) (95902491327371192585057211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95902491327371192585057211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95902491327371192585057211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10775437531422604920797108 : Int) * 95902491327371192585057211 = (10775437531422604920797108 : Int) * 95902491327371192585057211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH5)) = q11EdgeS003G036082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P07LogY ^ 2) 4 1 q11EdgeS003G036082P07LogH5 q11EdgeS003G036082P07LogH4 q11EdgeS003G036082P07LogH5_exact hBridge32
theorem q11EdgeS003G036082P07LogH3_exact : hsum (q11EdgeS003G036082P07LogY ^ 2) 3 3 = q11EdgeS003G036082P07LogH3 := by
  have hBridge1 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt2 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge6 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge8 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P07LogH3 = N3.frac (10433810645151987524538195624834501924420123810535) (72257031312654935642953206414943587140023287319517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P07LogH4 = N3.frac (10775437531422604920797108) (95902491327371192585057211) := rfl
  have hInt19 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95902491327371192585057211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10322433044664990806136172344991941020003326759931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13289462412743848174281 : Int) * (10775437531422604920797108 : Int) * (10322433044664990806136172344991941020003326759931 : Int) = (15911085783856674057431897120365843488113864372 : Int) * 968712033609810026111689 * 95902491327371192585057211 := rfl
  have hBridge23 : ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH4) = N3.frac (15911085783856674057431897120365843488113864372) (10322433044664990806136172344991941020003326759931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10322433044664990806136172344991941020003326759931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72257031312654935642953206414943587140023287319517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10322433044664990806136172344991941020003326759931 + (15911085783856674057431897120365843488113864372 : Int) * 7) * (72257031312654935642953206414943587140023287319517 : Int) = (10433810645151987524538195624834501924420123810535 : Int) * 7 * 10322433044664990806136172344991941020003326759931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH4)) = N3.frac (10433810645151987524538195624834501924420123810535) (72257031312654935642953206414943587140023287319517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72257031312654935642953206414943587140023287319517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72257031312654935642953206414943587140023287319517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10433810645151987524538195624834501924420123810535 : Int) * 72257031312654935642953206414943587140023287319517 = (10433810645151987524538195624834501924420123810535 : Int) * 72257031312654935642953206414943587140023287319517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH4)) = q11EdgeS003G036082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P07LogY ^ 2) 3 2 q11EdgeS003G036082P07LogH4 q11EdgeS003G036082P07LogH3 q11EdgeS003G036082P07LogH4_exact hBridge32
theorem q11EdgeS003G036082P07LogH2_exact : hsum (q11EdgeS003G036082P07LogY ^ 2) 2 4 = q11EdgeS003G036082P07LogH2 := by
  have hBridge1 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt2 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge6 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge8 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P07LogH2 = N3.frac (70689554417441853381860764949217518469173060993080679344345705197390785888) (349981278727448417428462993569126912532152653301509672165315965074357671065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P07LogH3 = N3.frac (10433810645151987524538195624834501924420123810535) (72257031312654935642953206414943587140023287319517) := rfl
  have hInt19 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72257031312654935642953206414943587140023287319517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69996255745489683485692598713825382506430530660301934433063193014871534213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13289462412743848174281 : Int) * (10433810645151987524538195624834501924420123810535 : Int) * (69996255745489683485692598713825382506430530660301934433063193014871534213 : Int) = (138659734390433979233633247078427192548506066555748982256502436503850335 : Int) * 968712033609810026111689 * 72257031312654935642953206414943587140023287319517 := rfl
  have hBridge23 : ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH3) = N3.frac (138659734390433979233633247078427192548506066555748982256502436503850335) (69996255745489683485692598713825382506430530660301934433063193014871534213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69996255745489683485692598713825382506430530660301934433063193014871534213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (349981278727448417428462993569126912532152653301509672165315965074357671065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69996255745489683485692598713825382506430530660301934433063193014871534213 + (138659734390433979233633247078427192548506066555748982256502436503850335 : Int) * 5) * (349981278727448417428462993569126912532152653301509672165315965074357671065 : Int) = (70689554417441853381860764949217518469173060993080679344345705197390785888 : Int) * 5 * 69996255745489683485692598713825382506430530660301934433063193014871534213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH3)) = N3.frac (70689554417441853381860764949217518469173060993080679344345705197390785888) (349981278727448417428462993569126912532152653301509672165315965074357671065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (349981278727448417428462993569126912532152653301509672165315965074357671065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (349981278727448417428462993569126912532152653301509672165315965074357671065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70689554417441853381860764949217518469173060993080679344345705197390785888 : Int) * 349981278727448417428462993569126912532152653301509672165315965074357671065 = (70689554417441853381860764949217518469173060993080679344345705197390785888 : Int) * 349981278727448417428462993569126912532152653301509672165315965074357671065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH3)) = q11EdgeS003G036082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P07LogY ^ 2) 2 3 q11EdgeS003G036082P07LogH3 q11EdgeS003G036082P07LogH2 q11EdgeS003G036082P07LogH3_exact hBridge32
theorem q11EdgeS003G036082P07LogH1_exact : hsum (q11EdgeS003G036082P07LogY ^ 2) 1 5 = q11EdgeS003G036082P07LogH1 := by
  have hBridge1 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt2 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge6 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge8 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P07LogH1 = N3.frac (341849354770640915160270659669887016964743531374073642150881852453688288332598439185628073351618369) (1017093228724284906207439931853344145049888479789970642715978811994539403323607629880911094840736355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P07LogH2 = N3.frac (70689554417441853381860764949217518469173060993080679344345705197390785888) (349981278727448417428462993569126912532152653301509672165315965074357671065) := rfl
  have hInt19 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (349981278727448417428462993569126912532152653301509672165315965074357671065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (339031076241428302069146643951114715016629493263323547571992937331513134441202543293637031613578785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13289462412743848174281 : Int) * (70689554417441853381860764949217518469173060993080679344345705197390785888 : Int) * (339031076241428302069146643951114715016629493263323547571992937331513134441202543293637031613578785 : Int) = (939426176404204363708005239590767316038012703583364859629638374058384630465298630663680579346528 : Int) * 968712033609810026111689 * 349981278727448417428462993569126912532152653301509672165315965074357671065 := rfl
  have hBridge23 : ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH2) = N3.frac (939426176404204363708005239590767316038012703583364859629638374058384630465298630663680579346528) (339031076241428302069146643951114715016629493263323547571992937331513134441202543293637031613578785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339031076241428302069146643951114715016629493263323547571992937331513134441202543293637031613578785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1017093228724284906207439931853344145049888479789970642715978811994539403323607629880911094840736355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 339031076241428302069146643951114715016629493263323547571992937331513134441202543293637031613578785 + (939426176404204363708005239590767316038012703583364859629638374058384630465298630663680579346528 : Int) * 3) * (1017093228724284906207439931853344145049888479789970642715978811994539403323607629880911094840736355 : Int) = (341849354770640915160270659669887016964743531374073642150881852453688288332598439185628073351618369 : Int) * 3 * 339031076241428302069146643951114715016629493263323547571992937331513134441202543293637031613578785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH2)) = N3.frac (341849354770640915160270659669887016964743531374073642150881852453688288332598439185628073351618369) (1017093228724284906207439931853344145049888479789970642715978811994539403323607629880911094840736355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1017093228724284906207439931853344145049888479789970642715978811994539403323607629880911094840736355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1017093228724284906207439931853344145049888479789970642715978811994539403323607629880911094840736355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (341849354770640915160270659669887016964743531374073642150881852453688288332598439185628073351618369 : Int) * 1017093228724284906207439931853344145049888479789970642715978811994539403323607629880911094840736355 = (341849354770640915160270659669887016964743531374073642150881852453688288332598439185628073351618369 : Int) * 1017093228724284906207439931853344145049888479789970642715978811994539403323607629880911094840736355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH2)) = q11EdgeS003G036082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P07LogY ^ 2) 1 4 q11EdgeS003G036082P07LogH2 q11EdgeS003G036082P07LogH1 q11EdgeS003G036082P07LogH2_exact hBridge32
theorem q11EdgeS003G036082P07LogH0_exact : hsum (q11EdgeS003G036082P07LogY ^ 2) 0 6 = q11EdgeS003G036082P07LogH0 := by
  have hBridge1 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt2 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge6 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge8 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P07LogH0 = N3.frac (329937814706438281890466228069819747303731385984782985939551345226030876478268514444376282872938653572119281224566515240428) (328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P07LogH1 = N3.frac (341849354770640915160270659669887016964743531374073642150881852453688288332598439185628073351618369) (1017093228724284906207439931853344145049888479789970642715978811994539403323607629880911094840736355) := rfl
  have hInt19 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1017093228724284906207439931853344145049888479789970642715978811994539403323607629880911094840736355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13289462412743848174281 : Int) * (341849354770640915160270659669887016964743531374073642150881852453688288332598439185628073351618369 : Int) * (328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865 : Int) = (1514331383681723113865658996557204728313674148379554709547364177602599356814165455076049144701083608337048966779104322563 : Int) * 968712033609810026111689 * 1017093228724284906207439931853344145049888479789970642715978811994539403323607629880911094840736355 := rfl
  have hBridge23 : ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH1) = N3.frac (1514331383681723113865658996557204728313674148379554709547364177602599356814165455076049144701083608337048966779104322563) (328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865 + (1514331383681723113865658996557204728313674148379554709547364177602599356814165455076049144701083608337048966779104322563 : Int) * 1) * (328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865 : Int) = (329937814706438281890466228069819747303731385984782985939551345226030876478268514444376282872938653572119281224566515240428 : Int) * 1 * 328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH1)) = N3.frac (329937814706438281890466228069819747303731385984782985939551345226030876478268514444376282872938653572119281224566515240428) (328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (329937814706438281890466228069819747303731385984782985939551345226030876478268514444376282872938653572119281224566515240428 : Int) * 328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865 = (329937814706438281890466228069819747303731385984782985939551345226030876478268514444376282872938653572119281224566515240428 : Int) * 328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P07LogY ^ 2) * q11EdgeS003G036082P07LogH1)) = q11EdgeS003G036082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P07LogY ^ 2) 0 5 q11EdgeS003G036082P07LogH1 q11EdgeS003G036082P07LogH0 q11EdgeS003G036082P07LogH1_exact hBridge32
theorem q11EdgeS003G036082P07LogP0_exact : (q11EdgeS003G036082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P07LogP0 := by
  have hBridge1 : q11EdgeS003G036082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082P07LogP1_exact : (q11EdgeS003G036082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P07LogP1 := by
  have hBridge1 : q11EdgeS003G036082P07LogP1 = N3.frac (13289462412743848174281) (968712033609810026111689) := rfl
  have hBridge2 : q11EdgeS003G036082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt4 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge8 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge10 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13289462412743848174281 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 1 * 968712033609810026111689 := rfl
  have hBridge15 : (q11EdgeS003G036082P07LogP0 * (q11EdgeS003G036082P07LogY ^ 2)) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13289462412743848174281 : Int) * 968712033609810026111689 = (13289462412743848174281 : Int) * 968712033609810026111689 := rfl
  have hBridge19 : (q11EdgeS003G036082P07LogP0 * (q11EdgeS003G036082P07LogY ^ 2)) = q11EdgeS003G036082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P07LogY ^ 2) 0 q11EdgeS003G036082P07LogP0 q11EdgeS003G036082P07LogP1 q11EdgeS003G036082P07LogP0_exact hBridge19
theorem q11EdgeS003G036082P07LogP2_exact : (q11EdgeS003G036082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P07LogP2 := by
  have hBridge1 : q11EdgeS003G036082P07LogP2 = N3.frac (176609811219731542449237659357925176949866961) (938403004060453709648742940453812820000302432721) := rfl
  have hBridge2 : q11EdgeS003G036082P07LogP1 = N3.frac (13289462412743848174281) (968712033609810026111689) := rfl
  have hBridge3 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt4 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge8 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge10 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge9.trans hBridge8
  have hInt11 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (938403004060453709648742940453812820000302432721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13289462412743848174281 : Int) * (13289462412743848174281 : Int) * (938403004060453709648742940453812820000302432721 : Int) = (176609811219731542449237659357925176949866961 : Int) * 968712033609810026111689 * 968712033609810026111689 := rfl
  have hBridge15 : (q11EdgeS003G036082P07LogP1 * (q11EdgeS003G036082P07LogY ^ 2)) = N3.frac (176609811219731542449237659357925176949866961) (938403004060453709648742940453812820000302432721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (938403004060453709648742940453812820000302432721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (938403004060453709648742940453812820000302432721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176609811219731542449237659357925176949866961 : Int) * 938403004060453709648742940453812820000302432721 = (176609811219731542449237659357925176949866961 : Int) * 938403004060453709648742940453812820000302432721 := rfl
  have hBridge19 : (q11EdgeS003G036082P07LogP1 * (q11EdgeS003G036082P07LogY ^ 2)) = q11EdgeS003G036082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P07LogY ^ 2) 1 q11EdgeS003G036082P07LogP1 q11EdgeS003G036082P07LogP2 q11EdgeS003G036082P07LogP1_exact hBridge19
theorem q11EdgeS003G036082P07LogP3_exact : (q11EdgeS003G036082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P07LogP3 := by
  have hBridge1 : q11EdgeS003G036082P07LogP3 = N3.frac (2347049447926409091745835669665820177417368224192532335205691830041) (909042282408956928385618165114615357226370528055869278351470039154175769) := rfl
  have hBridge2 : q11EdgeS003G036082P07LogP2 = N3.frac (176609811219731542449237659357925176949866961) (938403004060453709648742940453812820000302432721) := rfl
  have hBridge3 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt4 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge8 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge10 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge9.trans hBridge8
  have hInt11 : (938403004060453709648742940453812820000302432721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (909042282408956928385618165114615357226370528055869278351470039154175769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176609811219731542449237659357925176949866961 : Int) * (13289462412743848174281 : Int) * (909042282408956928385618165114615357226370528055869278351470039154175769 : Int) = (2347049447926409091745835669665820177417368224192532335205691830041 : Int) * 938403004060453709648742940453812820000302432721 * 968712033609810026111689 := rfl
  have hBridge15 : (q11EdgeS003G036082P07LogP2 * (q11EdgeS003G036082P07LogY ^ 2)) = N3.frac (2347049447926409091745835669665820177417368224192532335205691830041) (909042282408956928385618165114615357226370528055869278351470039154175769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (909042282408956928385618165114615357226370528055869278351470039154175769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (909042282408956928385618165114615357226370528055869278351470039154175769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2347049447926409091745835669665820177417368224192532335205691830041 : Int) * 909042282408956928385618165114615357226370528055869278351470039154175769 = (2347049447926409091745835669665820177417368224192532335205691830041 : Int) * 909042282408956928385618165114615357226370528055869278351470039154175769 := rfl
  have hBridge19 : (q11EdgeS003G036082P07LogP2 * (q11EdgeS003G036082P07LogY ^ 2)) = q11EdgeS003G036082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P07LogY ^ 2) 2 q11EdgeS003G036082P07LogP2 q11EdgeS003G036082P07LogP3 q11EdgeS003G036082P07LogP2_exact hBridge19
theorem q11EdgeS003G036082P07LogP4_exact : (q11EdgeS003G036082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P07LogP4 := by
  have hBridge1 : q11EdgeS003G036082P07LogP4 = N3.frac (31191025419069213413678630973692225138704853603730208379116144136762173287267515599375521) (880600198029683901478302971301596662380855826657983240446734902159774375171954657905550731463841) := rfl
  have hBridge2 : q11EdgeS003G036082P07LogP3 = N3.frac (2347049447926409091745835669665820177417368224192532335205691830041) (909042282408956928385618165114615357226370528055869278351470039154175769) := rfl
  have hBridge3 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt4 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge8 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge10 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge9.trans hBridge8
  have hInt11 : (909042282408956928385618165114615357226370528055869278351470039154175769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (880600198029683901478302971301596662380855826657983240446734902159774375171954657905550731463841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2347049447926409091745835669665820177417368224192532335205691830041 : Int) * (13289462412743848174281 : Int) * (880600198029683901478302971301596662380855826657983240446734902159774375171954657905550731463841 : Int) = (31191025419069213413678630973692225138704853603730208379116144136762173287267515599375521 : Int) * 909042282408956928385618165114615357226370528055869278351470039154175769 * 968712033609810026111689 := rfl
  have hBridge15 : (q11EdgeS003G036082P07LogP3 * (q11EdgeS003G036082P07LogY ^ 2)) = N3.frac (31191025419069213413678630973692225138704853603730208379116144136762173287267515599375521) (880600198029683901478302971301596662380855826657983240446734902159774375171954657905550731463841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (880600198029683901478302971301596662380855826657983240446734902159774375171954657905550731463841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (880600198029683901478302971301596662380855826657983240446734902159774375171954657905550731463841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31191025419069213413678630973692225138704853603730208379116144136762173287267515599375521 : Int) * 880600198029683901478302971301596662380855826657983240446734902159774375171954657905550731463841 = (31191025419069213413678630973692225138704853603730208379116144136762173287267515599375521 : Int) * 880600198029683901478302971301596662380855826657983240446734902159774375171954657905550731463841 := rfl
  have hBridge19 : (q11EdgeS003G036082P07LogP3 * (q11EdgeS003G036082P07LogY ^ 2)) = q11EdgeS003G036082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P07LogY ^ 2) 3 q11EdgeS003G036082P07LogP3 q11EdgeS003G036082P07LogP4 q11EdgeS003G036082P07LogP3_exact hBridge19
theorem q11EdgeS003G036082P07LogP5_exact : (q11EdgeS003G036082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P07LogP5 := by
  have hBridge1 : q11EdgeS003G036082P07LogP5 = N3.frac (414511959921658246999415270292641392079304137339765364585239542241968321389155112120960326624250820719573175401) (853048008630536516302858620969513097598487563211437483714296054671242278237543763608572035657759921983849953916330937449) := rfl
  have hBridge2 : q11EdgeS003G036082P07LogP4 = N3.frac (31191025419069213413678630973692225138704853603730208379116144136762173287267515599375521) (880600198029683901478302971301596662380855826657983240446734902159774375171954657905550731463841) := rfl
  have hBridge3 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt4 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge8 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge10 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge9.trans hBridge8
  have hInt11 : (880600198029683901478302971301596662380855826657983240446734902159774375171954657905550731463841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (853048008630536516302858620969513097598487563211437483714296054671242278237543763608572035657759921983849953916330937449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31191025419069213413678630973692225138704853603730208379116144136762173287267515599375521 : Int) * (13289462412743848174281 : Int) * (853048008630536516302858620969513097598487563211437483714296054671242278237543763608572035657759921983849953916330937449 : Int) = (414511959921658246999415270292641392079304137339765364585239542241968321389155112120960326624250820719573175401 : Int) * 880600198029683901478302971301596662380855826657983240446734902159774375171954657905550731463841 * 968712033609810026111689 := rfl
  have hBridge15 : (q11EdgeS003G036082P07LogP4 * (q11EdgeS003G036082P07LogY ^ 2)) = N3.frac (414511959921658246999415270292641392079304137339765364585239542241968321389155112120960326624250820719573175401) (853048008630536516302858620969513097598487563211437483714296054671242278237543763608572035657759921983849953916330937449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (853048008630536516302858620969513097598487563211437483714296054671242278237543763608572035657759921983849953916330937449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (853048008630536516302858620969513097598487563211437483714296054671242278237543763608572035657759921983849953916330937449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (414511959921658246999415270292641392079304137339765364585239542241968321389155112120960326624250820719573175401 : Int) * 853048008630536516302858620969513097598487563211437483714296054671242278237543763608572035657759921983849953916330937449 = (414511959921658246999415270292641392079304137339765364585239542241968321389155112120960326624250820719573175401 : Int) * 853048008630536516302858620969513097598487563211437483714296054671242278237543763608572035657759921983849953916330937449 := rfl
  have hBridge19 : (q11EdgeS003G036082P07LogP4 * (q11EdgeS003G036082P07LogY ^ 2)) = q11EdgeS003G036082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P07LogY ^ 2) 4 q11EdgeS003G036082P07LogP4 q11EdgeS003G036082P07LogP5 q11EdgeS003G036082P07LogP4_exact hBridge19
theorem q11EdgeS003G036082P07LogP6_exact : (q11EdgeS003G036082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P07LogP6 := by
  have hBridge1 : q11EdgeS003G036082P07LogP6 = N3.frac (5508641111011661702813905551353420015515000292380138162480131013268372984293648800370309129880518322204800916066742880415615630061681) (826357871207285803005991594867485096291851208855105800541600935173169948776376363366243408365331298551905989242554314221287412110340149746741361) := rfl
  have hBridge2 : q11EdgeS003G036082P07LogP5 = N3.frac (414511959921658246999415270292641392079304137339765364585239542241968321389155112120960326624250820719573175401) (853048008630536516302858620969513097598487563211437483714296054671242278237543763608572035657759921983849953916330937449) := rfl
  have hBridge3 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hInt4 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge8 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge10 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge9.trans hBridge8
  have hInt11 : (853048008630536516302858620969513097598487563211437483714296054671242278237543763608572035657759921983849953916330937449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (826357871207285803005991594867485096291851208855105800541600935173169948776376363366243408365331298551905989242554314221287412110340149746741361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (414511959921658246999415270292641392079304137339765364585239542241968321389155112120960326624250820719573175401 : Int) * (13289462412743848174281 : Int) * (826357871207285803005991594867485096291851208855105800541600935173169948776376363366243408365331298551905989242554314221287412110340149746741361 : Int) = (5508641111011661702813905551353420015515000292380138162480131013268372984293648800370309129880518322204800916066742880415615630061681 : Int) * 853048008630536516302858620969513097598487563211437483714296054671242278237543763608572035657759921983849953916330937449 * 968712033609810026111689 := rfl
  have hBridge15 : (q11EdgeS003G036082P07LogP5 * (q11EdgeS003G036082P07LogY ^ 2)) = N3.frac (5508641111011661702813905551353420015515000292380138162480131013268372984293648800370309129880518322204800916066742880415615630061681) (826357871207285803005991594867485096291851208855105800541600935173169948776376363366243408365331298551905989242554314221287412110340149746741361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (826357871207285803005991594867485096291851208855105800541600935173169948776376363366243408365331298551905989242554314221287412110340149746741361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (826357871207285803005991594867485096291851208855105800541600935173169948776376363366243408365331298551905989242554314221287412110340149746741361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5508641111011661702813905551353420015515000292380138162480131013268372984293648800370309129880518322204800916066742880415615630061681 : Int) * 826357871207285803005991594867485096291851208855105800541600935173169948776376363366243408365331298551905989242554314221287412110340149746741361 = (5508641111011661702813905551353420015515000292380138162480131013268372984293648800370309129880518322204800916066742880415615630061681 : Int) * 826357871207285803005991594867485096291851208855105800541600935173169948776376363366243408365331298551905989242554314221287412110340149746741361 := rfl
  have hBridge19 : (q11EdgeS003G036082P07LogP5 * (q11EdgeS003G036082P07LogY ^ 2)) = q11EdgeS003G036082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P07LogY ^ 2) 5 q11EdgeS003G036082P07LogP5 q11EdgeS003G036082P07LogP6 q11EdgeS003G036082P07LogP5_exact hBridge19
def q11EdgeS003G036082P07LogPositive : QI := ⟨((503371172243 : Rat) / 1099511627776), ((503371172249 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082P07LogPositive_exact : logPos q11EdgeS003G036082P07LogArgument q11EdgeS003G036082P07LogK = q11EdgeS003G036082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082P07LogArgument q11EdgeS003G036082P07LogK q11EdgeS003G036082P07LogDown q11EdgeS003G036082P07LogUp q11EdgeS003G036082P07LogY q11EdgeS003G036082P07LogH0 q11EdgeS003G036082P07LogP6 q11EdgeS003G036082P07LogPositive
    q11EdgeS003G036082P07LogDown_exact q11EdgeS003G036082P07LogUp_exact q11EdgeS003G036082P07LogY_exact q11EdgeS003G036082P07LogH0_exact q11EdgeS003G036082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P07LogDown = N3.frac (434475883229) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G036082P07LogUp = N3.frac (868951766459) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082P07LogY = N3.frac (-115279930659) (984231697117) := rfl
  have hBridge7 : q11EdgeS003G036082P07LogH0 = N3.frac (329937814706438281890466228069819747303731385984782985939551345226030876478268514444376282872938653572119281224566515240428) (328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865) := rfl
  have hBridge8 : q11EdgeS003G036082P07LogP6 = N3.frac (5508641111011661702813905551353420015515000292380138162480131013268372984293648800370309129880518322204800916066742880415615630061681) (826357871207285803005991594867485096291851208855105800541600935173169948776376363366243408365331298551905989242554314221287412110340149746741361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (434475883229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434475883228 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (984231697117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984231697116 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-115279930659 : Int) * 1 < (0 : Int) * 984231697117 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115279930658 rfl
  have hBridge16 : q11EdgeS003G036082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G036082P07LogY) = N3.frac (115279930659) (984231697117) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115279930659) (984231697117))
  have hInt18 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-115279930659 : Int) * (329937814706438281890466228069819747303731385984782985939551345226030876478268514444376282872938653572119281224566515240428 : Int) * (323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205 : Int) = (-38035208401140195577196042205070099879803056388287747048274451043227010122207788465530637802096537291354733395244948484249806553482052 : Int) * 984231697117 * 328423483322756558776600569073262542575417711836403431230003981048428277121454348989300233728237569963782232257787410917865 := rfl
  have hBridge22 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogH0) = N3.frac (-38035208401140195577196042205070099879803056388287747048274451043227010122207788465530637802096537291354733395244948484249806553482052) (323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38035208401140195577196042205070099879803056388287747048274451043227010122207788465530637802096537291354733395244948484249806553482052 : Int) * (323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205 : Int) = (-76070416802280391154392084410140199759606112776575494096548902086454020244415576931061275604193074582709466790489896968499613106964104 : Int) * 1 * 323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogH0)) = N3.frac (-76070416802280391154392084410140199759606112776575494096548902086454020244415576931061275604193074582709466790489896968499613106964104) (323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (826357871207285803005991594867485096291851208855105800541600935173169948776376363366243408365331298551905989242554314221287412110340149746741361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (813327610004338215587847247535862363045032878829108800617650786185643356968836865633482416844324498719699836307235978042067797909989064049379167477488356237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115279930659 : Int) * (5508641111011661702813905551353420015515000292380138162480131013268372984293648800370309129880518322204800916066742880415615630061681 : Int) * (813327610004338215587847247535862363045032878829108800617650786185643356968836865633482416844324498719699836307235978042067797909989064049379167477488356237 : Int) = (635035765302741082440752897140997422991071937879947053439549178674813446587120729800787770015020777138748469601073798270294098934307181572977779 : Int) * 984231697117 * 826357871207285803005991594867485096291851208855105800541600935173169948776376363366243408365331298551905989242554314221287412110340149746741361 := rfl
  have hBridge32 : ((-q11EdgeS003G036082P07LogY) * q11EdgeS003G036082P07LogP6) = N3.frac (635035765302741082440752897140997422991071937879947053439549178674813446587120729800787770015020777138748469601073798270294098934307181572977779) (813327610004338215587847247535862363045032878829108800617650786185643356968836865633482416844324498719699836307235978042067797909989064049379167477488356237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (984231697117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-115279930659 : Int) * (-115279930659 : Int) * (968712033609810026111689 : Int) = (13289462412743848174281 : Int) * 984231697117 * 984231697117 := rfl
  have hBridge37 : (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) = N3.frac (13289462412743848174281) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G036082P07LogY ^ 2) = (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogY) := pow_two q11EdgeS003G036082P07LogY
  have hBridge39 : (q11EdgeS003G036082P07LogY ^ 2) = N3.frac (13289462412743848174281) (968712033609810026111689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 968712033609810026111689 - (13289462412743848174281 : Int) * 1) * (968712033609810026111689 : Int) = (955422571197066177937408 : Int) * 1 * 968712033609810026111689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G036082P07LogY ^ 2)) = N3.frac (955422571197066177937408) (968712033609810026111689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (813327610004338215587847247535862363045032878829108800617650786185643356968836865633482416844324498719699836307235978042067797909989064049379167477488356237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (968712033609810026111689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (802169818702704505907494927852289388484847657119629868691506658859365029799096771905700353301621669436409160028665430243168464886654842281689734427877310464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (955422571197066177937408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (635035765302741082440752897140997422991071937879947053439549178674813446587120729800787770015020777138748469601073798270294098934307181572977779 : Int) * 968712033609810026111689 * (802169818702704505907494927852289388484847657119629868691506658859365029799096771905700353301621669436409160028665430243168464886654842281689734427877310464 : Int) = (635035765302741082440752897140997422991071937879947053439549178674813446587120729800787770015020777138748469601073798270294098934307181572977779 : Int) * 813327610004338215587847247535862363045032878829108800617650786185643356968836865633482416844324498719699836307235978042067797909989064049379167477488356237 * (955422571197066177937408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G036082P07LogY) * q11EdgeS003G036082P07LogP6) / ((1 : Rat) - (q11EdgeS003G036082P07LogY ^ 2))) = N3.frac (635035765302741082440752897140997422991071937879947053439549178674813446587120729800787770015020777138748469601073798270294098934307181572977779) (802169818702704505907494927852289388484847657119629868691506658859365029799096771905700353301621669436409160028665430243168464886654842281689734427877310464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (802169818702704505907494927852289388484847657119629868691506658859365029799096771905700353301621669436409160028665430243168464886654842281689734427877310464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (401084909351352252953747463926144694242423828559814934345753329429682514899548385952850176650810834718204580014332715121584232443327421140844867213938655232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (635035765302741082440752897140997422991071937879947053439549178674813446587120729800787770015020777138748469601073798270294098934307181572977779 : Int) * (401084909351352252953747463926144694242423828559814934345753329429682514899548385952850176650810834718204580014332715121584232443327421140844867213938655232 : Int) = (635035765302741082440752897140997422991071937879947053439549178674813446587120729800787770015020777138748469601073798270294098934307181572977779 : Int) * 1 * 802169818702704505907494927852289388484847657119629868691506658859365029799096771905700353301621669436409160028665430243168464886654842281689734427877310464 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G036082P07LogY) * q11EdgeS003G036082P07LogP6) / ((1 : Rat) - (q11EdgeS003G036082P07LogY ^ 2)))) = N3.frac (635035765302741082440752897140997422991071937879947053439549178674813446587120729800787770015020777138748469601073798270294098934307181572977779) (401084909351352252953747463926144694242423828559814934345753329429682514899548385952850176650810834718204580014332715121584232443327421140844867213938655232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G036082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G036082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G036082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G036082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((868951766459 : Int) * 549755813888 - (434475883229 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G036082P07LogUp - q11EdgeS003G036082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (868951766458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (434475883229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (868951766458 : Int) = (1 : Int) * 1099511627776 * (434475883229 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G036082P07LogUp - q11EdgeS003G036082P07LogDown) / q11EdgeS003G036082P07LogDown) = N3.frac (1) (868951766458) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (401084909351352252953747463926144694242423828559814934345753329429682514899548385952850176650810834718204580014332715121584232443327421140844867213938655232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76070416802280391154392084410140199759606112776575494096548902086454020244415576931061275604193074582709466790489896968499613106964104 : Int) * 401084909351352252953747463926144694242423828559814934345753329429682514899548385952850176650810834718204580014332715121584232443327421140844867213938655232 - (635035765302741082440752897140997422991071937879947053439549178674813446587120729800787770015020777138748469601073798270294098934307181572977779 : Int) * 323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205) * (154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320 : Int) = (-36339696606878106906114516351658634800299513247698716292225534114486329480283857860350605106287543778486289762435829306650326494837365111493296952347303846131 : Int) * 323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205 * 401084909351352252953747463926144694242423828559814934345753329429682514899548385952850176650810834718204580014332715121584232443327421140844867213938655232 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P07LogY) * q11EdgeS003G036082P07LogP6) / ((1 : Rat) - (q11EdgeS003G036082P07LogY ^ 2))))) = N3.frac (-36339696606878106906114516351658634800299513247698716292225534114486329480283857860350605106287543778486289762435829306650326494837365111493296952347303846131) (154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G036082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14726418504740773905486371384769983986218755149414896938621047194521691154129612788376552392059533249522091227104005367451661061351876939699675929772032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-36339696606878106906114516351658634800299513247698716292225534114486329480283857860350605106287543778486289762435829306650326494837365111493296952347303846131 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320) * (14726418504740773905486371384769983986218755149414896938621047194521691154129612788376552392059533249522091227104005367451661061351876939699675929772032000000000000000000000 : Int) = (6741951934309372905285985126674826459961216911539441469889113898526546081713853101154721528718997240632232464600243004301430150612869938001816442333318965541163334624153469 : Int) * 154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P07LogY) * q11EdgeS003G036082P07LogP6) / ((1 : Rat) - (q11EdgeS003G036082P07LogY ^ 2))))) + ((q11EdgeS003G036082P07LogK : Rat) * L2.lo)) = N3.frac (6741951934309372905285985126674826459961216911539441469889113898526546081713853101154721528718997240632232464600243004301430150612869938001816442333318965541163334624153469) (14726418504740773905486371384769983986218755149414896938621047194521691154129612788376552392059533249522091227104005367451661061351876939699675929772032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (401084909351352252953747463926144694242423828559814934345753329429682514899548385952850176650810834718204580014332715121584232443327421140844867213938655232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76070416802280391154392084410140199759606112776575494096548902086454020244415576931061275604193074582709466790489896968499613106964104 : Int) * 401084909351352252953747463926144694242423828559814934345753329429682514899548385952850176650810834718204580014332715121584232443327421140844867213938655232 + (635035765302741082440752897140997422991071937879947053439549178674813446587120729800787770015020777138748469601073798270294098934307181572977779 : Int) * 323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205) * (154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320 : Int) = (-36339696606389129366831405718179255069500945231995590900057974883337876612704251506478522144340937195574723764038992985057499670169238655313880422536110956301 : Int) * 323244802363833434111336339367005176187109842485924207780988817037960868156701397436979362716588027650813410679292766087087723644295205 * 401084909351352252953747463926144694242423828559814934345753329429682514899548385952850176650810834718204580014332715121584232443327421140844867213938655232 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P07LogY) * q11EdgeS003G036082P07LogP6) / ((1 : Rat) - (q11EdgeS003G036082P07LogY ^ 2))))) = N3.frac (-36339696606389129366831405718179255069500945231995590900057974883337876612704251506478522144340937195574723764038992985057499670169238655313880422536110956301) (154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (868951766458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-36339696606389129366831405718179255069500945231995590900057974883337876612704251506478522144340937195574723764038992985057499670169238655313880422536110956301 : Int) * 868951766458 + (1 : Int) * 154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320) * (154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320 : Int) = (-36339696606211423657422810762313711338244926726627737492027670139305357483140121008013139705271583648836206350219423409804279884600800938714157690703200149261 : Int) * 154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320 * 868951766458 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P07LogY) * q11EdgeS003G036082P07LogP6) / ((1 : Rat) - (q11EdgeS003G036082P07LogY ^ 2))))) + ((q11EdgeS003G036082P07LogUp - q11EdgeS003G036082P07LogDown) / q11EdgeS003G036082P07LogDown)) = N3.frac (-36339696606211423657422810762313711338244926726627737492027670139305357483140121008013139705271583648836206350219423409804279884600800938714157690703200149261) (154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G036082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14726418504740773905486371384769983986218755149414896938621047194521691154129612788376552392059533249522091227104005367451661061351876939699675929772032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-36339696606211423657422810762313711338244926726627737492027670139305357483140121008013139705271583648836206350219423409804279884600800938714157690703200149261 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320) * (14726418504740773905486371384769983986218755149414896938621047194521691154129612788376552392059533249522091227104005367451661061351876939699675929772032000000000000000000000 : Int) = (6741951934372952774446267574436857450508566774084697560766761026553174647203321855366900061248092533509613859008179869937545737231491980476653668355541937839711582331269251 : Int) * 154417690100270617387192773611565707283333173995528749723115031830427768236326128591847318010562171366508763305518095321809929490681057139225273877366382264320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P07LogY) * q11EdgeS003G036082P07LogP6) / ((1 : Rat) - (q11EdgeS003G036082P07LogY ^ 2))))) + ((q11EdgeS003G036082P07LogUp - q11EdgeS003G036082P07LogDown) / q11EdgeS003G036082P07LogDown)) + ((q11EdgeS003G036082P07LogK : Rat) * L2.hi)) = N3.frac (6741951934372952774446267574436857450508566774084697560766761026553174647203321855366900061248092533509613859008179869937545737231491980476653668355541937839711582331269251) (14726418504740773905486371384769983986218755149414896938621047194521691154129612788376552392059533249522091227104005367451661061351876939699675929772032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14726418504740773905486371384769983986218755149414896938621047194521691154129612788376552392059533249522091227104005367451661061351876939699675929772032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (503371172243 : Int) * 14726418504740773905486371384769983986218755149414896938621047194521691154129612788376552392059533249522091227104005367451661061351876939699675929772032000000000000000000000 ≤ (6741951934309372905285985126674826459961216911539441469889113898526546081713853101154721528718997240632232464600243004301430150612869938001816442333318965541163334624153469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7679811821083728417845963171000559643381401022949166532577846307246551454784390783902811286628204013315966889915448574909632102448100218110079766669174785291161866227154944 rfl
  have hInt115 : (6741951934309372905285985126674826459961216911539441469889113898526546081713853101154721528718997240632232464600243004301430150612869938001816442333318965541163334624153469 : Int) * 1099511627776 < ((503371172243 : Int)+1) * 14726418504740773905486371384769983986218755149414896938621047194521691154129612788376552392059533249522091227104005367451661061351876939699675929772032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7046606683657045487640408213769424342837354126465730406043200887275139699345222004473741105431329236206124337188556792542028958903776721589596163102857214708838133772845055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P07LogY) * q11EdgeS003G036082P07LogP6) / ((1 : Rat) - (q11EdgeS003G036082P07LogY ^ 2))))) + ((q11EdgeS003G036082P07LogK : Rat) * L2.lo))) = N3.frac (503371172243) 1099511627776 := root129_rdn_cert (503371172243 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14726418504740773905486371384769983986218755149414896938621047194521691154129612788376552392059533249522091227104005367451661061351876939699675929772032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((503371172249 : Int)-1) * 14726418504740773905486371384769983986218755149414896938621047194521691154129612788376552392059533249522091227104005367451661061351876939699675929772032000000000000000000000 < (6741951934372952774446267574436857450508566774084697560766761026553174647203321855366900061248092533509613859008179869937545737231491980476653668355541937839711582331269251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3954524731587115277166488951624956282392004223535060028962455049303703813459601626208580878559613503552837663800268074377572431310805423946505939806754863414495031146315775 rfl
  have hInt119 : (6741951934372952774446267574436857450508566774084697560766761026553174647203321855366900061248092533509613859008179869937545737231491980476653668355541937839711582331269251 : Int) * 1099511627776 ≤ (503371172249 : Int) * 14726418504740773905486371384769983986218755149414896938621047194521691154129612788376552392059533249522091227104005367451661061351876939699675929772032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10771893773153658628319882433145027703826750925879836909658592145217987340670011162167971513499919745969253563303737293074088630041071515753169989965277136585504968853684224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P07LogY) * q11EdgeS003G036082P07LogP6) / ((1 : Rat) - (q11EdgeS003G036082P07LogY ^ 2))))) + ((q11EdgeS003G036082P07LogUp - q11EdgeS003G036082P07LogDown) / q11EdgeS003G036082P07LogDown)) + ((q11EdgeS003G036082P07LogK : Rat) * L2.hi))) = N3.frac (503371172249) 1099511627776 := root129_rup_cert (503371172249 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G036082P07LogPositive.lo = N3.frac (503371172243) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G036082P07LogPositive.hi = N3.frac (503371172249) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (503371172243 : Int) * 1099511627776 = (503371172243 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P07LogY) * q11EdgeS003G036082P07LogP6) / ((1 : Rat) - (q11EdgeS003G036082P07LogY ^ 2))))) + ((q11EdgeS003G036082P07LogK : Rat) * L2.lo))) = q11EdgeS003G036082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (503371172249 : Int) * 1099511627776 = (503371172249 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G036082P07LogY * q11EdgeS003G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P07LogY) * q11EdgeS003G036082P07LogP6) / ((1 : Rat) - (q11EdgeS003G036082P07LogY ^ 2))))) + ((q11EdgeS003G036082P07LogUp - q11EdgeS003G036082P07LogDown) / q11EdgeS003G036082P07LogDown)) + ((q11EdgeS003G036082P07LogK : Rat) * L2.hi))) = q11EdgeS003G036082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G036082P07LogValue : QI := ⟨((503371172243 : Rat) / 1099511627776), ((503371172249 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082P07LogValue_exact : logI q11EdgeS003G036082P07LogArgument = q11EdgeS003G036082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082P07LogArgument q11EdgeS003G036082P07LogK q11EdgeS003G036082P07LogPositive q11EdgeS003G036082P07LogValue q11EdgeS003G036082P07LogK_exact q11EdgeS003G036082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P07LogArgument = N3.frac (166787041899255995450634322054447256009) (105520409192538422714927015988750390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (105520409192538422714927015988750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105520409192538422714927015988750390624 rfl
  have hInt7 : (0 : Int) * 105520409192538422714927015988750390625 < (166787041899255995450634322054447256009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166787041899255995450634322054447256008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P07LogPositive.lo = N3.frac (503371172243) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G036082P07LogPositive.hi = N3.frac (503371172249) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G036082P07LogValue.lo = N3.frac (503371172243) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G036082P07LogValue.hi = N3.frac (503371172249) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (503371172243 : Int) * 1099511627776 = (503371172243 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G036082P07LogPositive.lo = q11EdgeS003G036082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (503371172249 : Int) * 1099511627776 = (503371172249 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G036082P07LogPositive.hi = q11EdgeS003G036082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082P07AtanMagnitude : Rat := ((11867543658761876003 : Rat) / 5093962053906250000)
def q11EdgeS003G036082P07AtanReduced : Rat := ((5093962053906250000 : Rat) / 11867543658761876003)
def q11EdgeS003G036082P07AtanRatio : Rat := ((-1679619550949376003 : Rat) / 28829049371430002006)
def q11EdgeS003G036082P07AtanDown : Rat := ((-64059039989 : Rat) / 1099511627776)
def q11EdgeS003G036082P07AtanUp : Rat := ((-16014759997 : Rat) / 274877906944)
def q11EdgeS003G036082P07AtanIndex : Nat := 2
theorem q11EdgeS003G036082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082P07AtanArgument = q11EdgeS003G036082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082P07AtanArgument = N3.frac (11867543658761876003) (5093962053906250000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5093962053906250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5093962053906249999 rfl
  have hInt5 : (0 : Int) * 5093962053906250000 ≤ (11867543658761876003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11867543658761876003 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082P07AtanMagnitude = N3.frac (11867543658761876003) (5093962053906250000) := rfl
  have hInt8 : (5093962053906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5093962053906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11867543658761876003 : Int) * 5093962053906250000 = (11867543658761876003 : Int) * 5093962053906250000 := rfl
  have hBridge11 : q11EdgeS003G036082P07AtanArgument = q11EdgeS003G036082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082P07AtanMagnitude = q11EdgeS003G036082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G036082P07AtanMagnitude = N3.frac (11867543658761876003) (5093962053906250000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5093962053906250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5093962053906249999 rfl
  have hInt5 : (1 : Int) * 5093962053906250000 < (11867543658761876003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6773581604855626002 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5093962053906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11867543658761876003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11867543658761876003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5093962053906250000 * (11867543658761876003 : Int) = (5093962053906250000 : Int) * 1 * (11867543658761876003 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082P07AtanMagnitude) = N3.frac (5093962053906250000) (11867543658761876003) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082P07AtanReduced = N3.frac (5093962053906250000) (11867543658761876003) := rfl
  have hInt14 : (11867543658761876003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11867543658761876003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5093962053906250000 : Int) * 11867543658761876003 = (5093962053906250000 : Int) * 11867543658761876003 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082P07AtanMagnitude) = q11EdgeS003G036082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082P07AtanIndex_exact : atIdx q11EdgeS003G036082P07AtanReduced = q11EdgeS003G036082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G036082P07AtanReduced = N3.frac (5093962053906250000) (11867543658761876003) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11867543658761876003 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11867543658761876002 rfl
  have hInt12 : (1 : Int) * 11867543658761876003 ≤ (5093962053906250000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28884152772488123997 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11867543658761876003 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11867543658761876002 rfl
  have hInt24 : (3 : Int) * 11867543658761876003 ≤ (5093962053906250000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5149065454964371991 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (11867543658761876003 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11867543658761876002 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5093962053906250000 : Int) * 8 < (5 : Int) * 11867543658761876003 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18586021862559380014 rfl
  have hBridge37 : q11EdgeS003G036082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G036082P07AtanIndex]
theorem q11EdgeS003G036082P07AtanRatio_exact : (q11EdgeS003G036082P07AtanReduced - (q11EdgeS003G036082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082P07AtanReduced * ((q11EdgeS003G036082P07AtanIndex : Rat) / 4)) = q11EdgeS003G036082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G036082P07AtanReduced = N3.frac (5093962053906250000) (11867543658761876003) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G036082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G036082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G036082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11867543658761876003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23735087317523752006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5093962053906250000 : Int) * 2 - (1 : Int) * 11867543658761876003) * (23735087317523752006 : Int) = (-1679619550949376003 : Int) * 11867543658761876003 * 2 := rfl
  have hBridge16 : (q11EdgeS003G036082P07AtanReduced - ((q11EdgeS003G036082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1679619550949376003) (23735087317523752006) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11867543658761876003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11867543658761876003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5093962053906250000 : Int) * (1 : Int) * (11867543658761876003 : Int) = (2546981026953125000 : Int) * 11867543658761876003 * 2 := rfl
  have hBridge22 : (q11EdgeS003G036082P07AtanReduced * ((q11EdgeS003G036082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2546981026953125000) (11867543658761876003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11867543658761876003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11867543658761876003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11867543658761876003 + (2546981026953125000 : Int) * 1) * (11867543658761876003 : Int) = (14414524685715001003 : Int) * 1 * 11867543658761876003 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082P07AtanReduced * ((q11EdgeS003G036082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (14414524685715001003) (11867543658761876003) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23735087317523752006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11867543658761876003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28829049371430002006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14414524685715001003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1679619550949376003 : Int) * 11867543658761876003 * (28829049371430002006 : Int) = (-1679619550949376003 : Int) * 23735087317523752006 * (14414524685715001003 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P07AtanReduced - ((q11EdgeS003G036082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P07AtanReduced * ((q11EdgeS003G036082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1679619550949376003) (28829049371430002006) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082P07AtanRatio = N3.frac (-1679619550949376003) (28829049371430002006) := rfl
  have hInt35 : (28829049371430002006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28829049371430002006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1679619550949376003 : Int) * 28829049371430002006 = (-1679619550949376003 : Int) * 28829049371430002006 := rfl
  have hBridge38 : ((q11EdgeS003G036082P07AtanReduced - ((q11EdgeS003G036082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P07AtanReduced * ((q11EdgeS003G036082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082P07AtanDown_exact : rdn q11EdgeS003G036082P07AtanRatio = q11EdgeS003G036082P07AtanDown := by
  have hBridge1 : q11EdgeS003G036082P07AtanRatio = N3.frac (-1679619550949376003) (28829049371430002006) := rfl
  have hInt2 : 0 < (28829049371430002006 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-64059039989 : Int) * 28829049371430002006 ≤ (-1679619550949376003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20547237386701558606 rfl
  have hInt4 : (-1679619550949376003 : Int) * 1099511627776 < ((-64059039989 : Int)+1) * 28829049371430002006 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8281811984728443399 rfl
  have hBridge5 : (rdn q11EdgeS003G036082P07AtanRatio) = N3.frac (-64059039989) 1099511627776 := root129_rdn_cert (-64059039989 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64059039989 : Int) * 1099511627776 = (-64059039989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082P07AtanRatio) = q11EdgeS003G036082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082P07AtanUp_exact : rup q11EdgeS003G036082P07AtanRatio = q11EdgeS003G036082P07AtanUp := by
  have hBridge1 : q11EdgeS003G036082P07AtanRatio = N3.frac (-1679619550949376003) (28829049371430002006) := rfl
  have hInt2 : 0 < (28829049371430002006 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-64059039988 : Int)-1) * 28829049371430002006 < (-1679619550949376003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20547237386701558605 rfl
  have hInt4 : (-1679619550949376003 : Int) * 1099511627776 ≤ (-64059039988 : Int) * 28829049371430002006 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281811984728443400 rfl
  have hBridge5 : (rup q11EdgeS003G036082P07AtanRatio) = N3.frac (-64059039988) 1099511627776 := root129_rup_cert (-64059039988 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P07AtanUp = N3.frac (-16014759997) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64059039988 : Int) * 274877906944 = (-16014759997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082P07AtanRatio) = q11EdgeS003G036082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082P07AtanH0 : Rat := ((1276770377887263722435313127466229869814176310102748452985810315396146849410628957415862450266757654200573484655787306827739 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G036082P07AtanH1 : Rat := ((351721810624485254693182470106216840323200507711701617443451257435652637344164754801498518188546061 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G036082P07AtanH2 : Rat := ((174494876891164821331739405657118335793864546229720625386849219377194257099 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G036082P07AtanH3 : Rat := ((144307733637714480054669259825894814326736442515215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G036082P07AtanH4 : Rat := ((13261251970322110211686847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G036082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P07AtanP1 : Rat := ((4103560604312301120121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G036082P07AtanP2 : Rat := ((16839209633263937962324746615796831271054641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G036082P07AtanP3 : Rat := ((69100717258818087786516527913735673537205924777875968549295531561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G036082P07AtanP4 : Rat := ((283558981073009008044456191821976441584822975261065063814000508364110984755960407638881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G036082P07AtanP5 : Rat := ((1163601463730137200557819661056736275573904168126387150555404961587511027692378972826339521380874301171024601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G036082P07AtanP6 : Rat := ((4774909125683119944221272587848274295436295936189058807693957932651997988428540056240923196495664715100945691900433088881547096721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G036082P07AtanH6_exact : hsum (-q11EdgeS003G036082P07AtanDown ^ 2) 6 0 = q11EdgeS003G036082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64059039989 : Int) * (-64059039989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07AtanDown ^ 2) = (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) := pow_two q11EdgeS003G036082P07AtanDown
  have hBridge8 : (q11EdgeS003G036082P07AtanDown ^ 2) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P07AtanDown ^ 2)) = N3.frac (-4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082P07AtanH5_exact : hsum (-q11EdgeS003G036082P07AtanDown ^ 2) 5 1 = q11EdgeS003G036082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64059039989 : Int) * (-64059039989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07AtanDown ^ 2) = (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) := pow_two q11EdgeS003G036082P07AtanDown
  have hBridge8 : (q11EdgeS003G036082P07AtanDown ^ 2) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P07AtanDown ^ 2)) = N3.frac (-4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4103560604312301120121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH6)) = q11EdgeS003G036082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P07AtanDown ^ 2) 5 0 q11EdgeS003G036082P07AtanH6 q11EdgeS003G036082P07AtanH5 q11EdgeS003G036082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_53a444c01f0febf3 : q11EdgeS003G036082P07AtanH4 = N3.frac (13261251970322110211686847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanH4_exact : hsum (-q11EdgeS003G036082P07AtanDown ^ 2) 4 2 = q11EdgeS003G036082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64059039989 : Int) * (-64059039989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07AtanDown ^ 2) = (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) := pow_two q11EdgeS003G036082P07AtanDown
  have hBridge8 : (q11EdgeS003G036082P07AtanDown ^ 2) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P07AtanDown ^ 2)) = N3.frac (-4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P07AtanH4 = N3.frac (13261251970322110211686847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_53a444c01f0febf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4103560604312301120121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4103560604312301120121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH5) = N3.frac (-4103560604312301120121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4103560604312301120121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13261251970322110211686847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH5)) = N3.frac (13261251970322110211686847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13261251970322110211686847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13261251970322110211686847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH5)) = q11EdgeS003G036082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P07AtanDown ^ 2) 4 1 q11EdgeS003G036082P07AtanH5 q11EdgeS003G036082P07AtanH4 q11EdgeS003G036082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c2d514285ae01430 : q11EdgeS003G036082P07AtanH3 = N3.frac (144307733637714480054669259825894814326736442515215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanH3_exact : hsum (-q11EdgeS003G036082P07AtanDown ^ 2) 3 3 = q11EdgeS003G036082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64059039989 : Int) * (-64059039989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07AtanDown ^ 2) = (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) := pow_two q11EdgeS003G036082P07AtanDown
  have hBridge8 : (q11EdgeS003G036082P07AtanDown ^ 2) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P07AtanDown ^ 2)) = N3.frac (-4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P07AtanH3 = N3.frac (144307733637714480054669259825894814326736442515215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2d514285ae01430
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P07AtanH4 = N3.frac (13261251970322110211686847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_53a444c01f0febf3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4103560604312301120121 : Int) * (13261251970322110211686847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-54418351149272692499362659002457802742982748487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH4) = N3.frac (-54418351149272692499362659002457802742982748487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-54418351149272692499362659002457802742982748487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144307733637714480054669259825894814326736442515215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH4)) = N3.frac (144307733637714480054669259825894814326736442515215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144307733637714480054669259825894814326736442515215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144307733637714480054669259825894814326736442515215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH4)) = q11EdgeS003G036082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P07AtanDown ^ 2) 3 2 q11EdgeS003G036082P07AtanH4 q11EdgeS003G036082P07AtanH3 q11EdgeS003G036082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_296ed92375d93a0a : q11EdgeS003G036082P07AtanH2 = N3.frac (174494876891164821331739405657118335793864546229720625386849219377194257099) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanH2_exact : hsum (-q11EdgeS003G036082P07AtanDown ^ 2) 2 4 = q11EdgeS003G036082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64059039989 : Int) * (-64059039989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07AtanDown ^ 2) = (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) := pow_two q11EdgeS003G036082P07AtanDown
  have hBridge8 : (q11EdgeS003G036082P07AtanDown ^ 2) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P07AtanDown ^ 2)) = N3.frac (-4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P07AtanH2 = N3.frac (174494876891164821331739405657118335793864546229720625386849219377194257099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_296ed92375d93a0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P07AtanH3 = N3.frac (144307733637714480054669259825894814326736442515215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2d514285ae01430
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4103560604312301120121 : Int) * (144307733637714480054669259825894814326736442515215 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-84596504379045459401409383286119454611271912193130293437958910155020145 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH3) = N3.frac (-84596504379045459401409383286119454611271912193130293437958910155020145) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-84596504379045459401409383286119454611271912193130293437958910155020145 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174494876891164821331739405657118335793864546229720625386849219377194257099 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH3)) = N3.frac (174494876891164821331739405657118335793864546229720625386849219377194257099) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174494876891164821331739405657118335793864546229720625386849219377194257099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174494876891164821331739405657118335793864546229720625386849219377194257099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH3)) = q11EdgeS003G036082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P07AtanDown ^ 2) 2 3 q11EdgeS003G036082P07AtanH3 q11EdgeS003G036082P07AtanH2 q11EdgeS003G036082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a283a6a60d86ade6 : q11EdgeS003G036082P07AtanH1 = N3.frac (351721810624485254693182470106216840323200507711701617443451257435652637344164754801498518188546061) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanH1_exact : hsum (-q11EdgeS003G036082P07AtanDown ^ 2) 1 5 = q11EdgeS003G036082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64059039989 : Int) * (-64059039989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07AtanDown ^ 2) = (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) := pow_two q11EdgeS003G036082P07AtanDown
  have hBridge8 : (q11EdgeS003G036082P07AtanDown ^ 2) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P07AtanDown ^ 2)) = N3.frac (-4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P07AtanH1 = N3.frac (351721810624485254693182470106216840323200507711701617443451257435652637344164754801498518188546061) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a283a6a60d86ade6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P07AtanH2 = N3.frac (174494876891164821331739405657118335793864546229720625386849219377194257099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_296ed92375d93a0a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4103560604312301120121 : Int) * (174494876891164821331739405657118335793864546229720625386849219377194257099 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-716050302464908901996111411759258586245738477146089597810607855013617409640935952290226155988979 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH2) = N3.frac (-716050302464908901996111411759258586245738477146089597810607855013617409640935952290226155988979) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-716050302464908901996111411759258586245738477146089597810607855013617409640935952290226155988979 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351721810624485254693182470106216840323200507711701617443451257435652637344164754801498518188546061 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH2)) = N3.frac (351721810624485254693182470106216840323200507711701617443451257435652637344164754801498518188546061) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351721810624485254693182470106216840323200507711701617443451257435652637344164754801498518188546061 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351721810624485254693182470106216840323200507711701617443451257435652637344164754801498518188546061 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH2)) = q11EdgeS003G036082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P07AtanDown ^ 2) 1 4 q11EdgeS003G036082P07AtanH2 q11EdgeS003G036082P07AtanH1 q11EdgeS003G036082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_316e2f6538796618 : q11EdgeS003G036082P07AtanH0 = N3.frac (1276770377887263722435313127466229869814176310102748452985810315396146849410628957415862450266757654200573484655787306827739) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanH0_exact : hsum (-q11EdgeS003G036082P07AtanDown ^ 2) 0 6 = q11EdgeS003G036082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64059039989 : Int) * (-64059039989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P07AtanDown ^ 2) = (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) := pow_two q11EdgeS003G036082P07AtanDown
  have hBridge8 : (q11EdgeS003G036082P07AtanDown ^ 2) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P07AtanDown ^ 2)) = N3.frac (-4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P07AtanH0 = N3.frac (1276770377887263722435313127466229869814176310102748452985810315396146849410628957415862450266757654200573484655787306827739) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_316e2f6538796618
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P07AtanH1 = N3.frac (351721810624485254693182470106216840323200507711701617443451257435652637344164754801498518188546061) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a283a6a60d86ade6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4103560604312301120121 : Int) * (351721810624485254693182470106216840323200507711701617443451257435652637344164754801498518188546061 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1443311765756029444366862675261007979028057347717185865366066091473723487707433925811999606910572360198585470722702393381 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH1) = N3.frac (-1443311765756029444366862675261007979028057347717185865366066091473723487707433925811999606910572360198585470722702393381) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1443311765756029444366862675261007979028057347717185865366066091473723487707433925811999606910572360198585470722702393381 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276770377887263722435313127466229869814176310102748452985810315396146849410628957415862450266757654200573484655787306827739 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH1)) = N3.frac (1276770377887263722435313127466229869814176310102748452985810315396146849410628957415862450266757654200573484655787306827739) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276770377887263722435313127466229869814176310102748452985810315396146849410628957415862450266757654200573484655787306827739 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276770377887263722435313127466229869814176310102748452985810315396146849410628957415862450266757654200573484655787306827739 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P07AtanDown ^ 2)) * q11EdgeS003G036082P07AtanH1)) = q11EdgeS003G036082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P07AtanDown ^ 2) 0 5 q11EdgeS003G036082P07AtanH1 q11EdgeS003G036082P07AtanH0 q11EdgeS003G036082P07AtanH1_exact hBridge33
theorem q11EdgeS003G036082P07AtanP0_exact : (q11EdgeS003G036082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G036082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6c032101b0ea0507 : q11EdgeS003G036082P07AtanP1 = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanP1_exact : (q11EdgeS003G036082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G036082P07AtanP1 = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c032101b0ea0507
  have hBridge2 : q11EdgeS003G036082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64059039989 : Int) * (-64059039989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P07AtanDown ^ 2) = (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) := pow_two q11EdgeS003G036082P07AtanDown
  have hBridge10 : (q11EdgeS003G036082P07AtanDown ^ 2) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4103560604312301120121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P07AtanP0 * (q11EdgeS003G036082P07AtanDown ^ 2)) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4103560604312301120121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4103560604312301120121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P07AtanP0 * (q11EdgeS003G036082P07AtanDown ^ 2)) = q11EdgeS003G036082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P07AtanDown ^ 2) 0 q11EdgeS003G036082P07AtanP0 q11EdgeS003G036082P07AtanP1 q11EdgeS003G036082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a525edb3d03f0582 : q11EdgeS003G036082P07AtanP2 = N3.frac (16839209633263937962324746615796831271054641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanP2_exact : (q11EdgeS003G036082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G036082P07AtanP2 = N3.frac (16839209633263937962324746615796831271054641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a525edb3d03f0582
  have hBridge2 : q11EdgeS003G036082P07AtanP1 = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c032101b0ea0507
  have hBridge3 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64059039989 : Int) * (-64059039989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P07AtanDown ^ 2) = (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) := pow_two q11EdgeS003G036082P07AtanDown
  have hBridge10 : (q11EdgeS003G036082P07AtanDown ^ 2) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4103560604312301120121 : Int) * (4103560604312301120121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16839209633263937962324746615796831271054641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P07AtanP1 * (q11EdgeS003G036082P07AtanDown ^ 2)) = N3.frac (16839209633263937962324746615796831271054641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16839209633263937962324746615796831271054641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16839209633263937962324746615796831271054641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P07AtanP1 * (q11EdgeS003G036082P07AtanDown ^ 2)) = q11EdgeS003G036082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P07AtanDown ^ 2) 1 q11EdgeS003G036082P07AtanP1 q11EdgeS003G036082P07AtanP2 q11EdgeS003G036082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1c5aed74b4607d5e : q11EdgeS003G036082P07AtanP3 = N3.frac (69100717258818087786516527913735673537205924777875968549295531561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanP3_exact : (q11EdgeS003G036082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G036082P07AtanP3 = N3.frac (69100717258818087786516527913735673537205924777875968549295531561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c5aed74b4607d5e
  have hBridge2 : q11EdgeS003G036082P07AtanP2 = N3.frac (16839209633263937962324746615796831271054641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a525edb3d03f0582
  have hBridge3 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64059039989 : Int) * (-64059039989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P07AtanDown ^ 2) = (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) := pow_two q11EdgeS003G036082P07AtanDown
  have hBridge10 : (q11EdgeS003G036082P07AtanDown ^ 2) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16839209633263937962324746615796831271054641 : Int) * (4103560604312301120121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (69100717258818087786516527913735673537205924777875968549295531561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P07AtanP2 * (q11EdgeS003G036082P07AtanDown ^ 2)) = N3.frac (69100717258818087786516527913735673537205924777875968549295531561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69100717258818087786516527913735673537205924777875968549295531561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (69100717258818087786516527913735673537205924777875968549295531561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P07AtanP2 * (q11EdgeS003G036082P07AtanDown ^ 2)) = q11EdgeS003G036082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P07AtanDown ^ 2) 2 q11EdgeS003G036082P07AtanP2 q11EdgeS003G036082P07AtanP3 q11EdgeS003G036082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb0b596043ec7e91 : q11EdgeS003G036082P07AtanP4 = N3.frac (283558981073009008044456191821976441584822975261065063814000508364110984755960407638881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanP4_exact : (q11EdgeS003G036082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G036082P07AtanP4 = N3.frac (283558981073009008044456191821976441584822975261065063814000508364110984755960407638881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb0b596043ec7e91
  have hBridge2 : q11EdgeS003G036082P07AtanP3 = N3.frac (69100717258818087786516527913735673537205924777875968549295531561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c5aed74b4607d5e
  have hBridge3 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64059039989 : Int) * (-64059039989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P07AtanDown ^ 2) = (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) := pow_two q11EdgeS003G036082P07AtanDown
  have hBridge10 : (q11EdgeS003G036082P07AtanDown ^ 2) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69100717258818087786516527913735673537205924777875968549295531561 : Int) * (4103560604312301120121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (283558981073009008044456191821976441584822975261065063814000508364110984755960407638881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P07AtanP3 * (q11EdgeS003G036082P07AtanDown ^ 2)) = N3.frac (283558981073009008044456191821976441584822975261065063814000508364110984755960407638881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (283558981073009008044456191821976441584822975261065063814000508364110984755960407638881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (283558981073009008044456191821976441584822975261065063814000508364110984755960407638881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P07AtanP3 * (q11EdgeS003G036082P07AtanDown ^ 2)) = q11EdgeS003G036082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P07AtanDown ^ 2) 3 q11EdgeS003G036082P07AtanP3 q11EdgeS003G036082P07AtanP4 q11EdgeS003G036082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_27784f20ff5f8339 : q11EdgeS003G036082P07AtanP5 = N3.frac (1163601463730137200557819661056736275573904168126387150555404961587511027692378972826339521380874301171024601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanP5_exact : (q11EdgeS003G036082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G036082P07AtanP5 = N3.frac (1163601463730137200557819661056736275573904168126387150555404961587511027692378972826339521380874301171024601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27784f20ff5f8339
  have hBridge2 : q11EdgeS003G036082P07AtanP4 = N3.frac (283558981073009008044456191821976441584822975261065063814000508364110984755960407638881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb0b596043ec7e91
  have hBridge3 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64059039989 : Int) * (-64059039989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P07AtanDown ^ 2) = (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) := pow_two q11EdgeS003G036082P07AtanDown
  have hBridge10 : (q11EdgeS003G036082P07AtanDown ^ 2) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (283558981073009008044456191821976441584822975261065063814000508364110984755960407638881 : Int) * (4103560604312301120121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1163601463730137200557819661056736275573904168126387150555404961587511027692378972826339521380874301171024601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P07AtanP4 * (q11EdgeS003G036082P07AtanDown ^ 2)) = N3.frac (1163601463730137200557819661056736275573904168126387150555404961587511027692378972826339521380874301171024601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1163601463730137200557819661056736275573904168126387150555404961587511027692378972826339521380874301171024601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1163601463730137200557819661056736275573904168126387150555404961587511027692378972826339521380874301171024601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P07AtanP4 * (q11EdgeS003G036082P07AtanDown ^ 2)) = q11EdgeS003G036082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P07AtanDown ^ 2) 4 q11EdgeS003G036082P07AtanP4 q11EdgeS003G036082P07AtanP5 q11EdgeS003G036082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2a15eb2596d869fd : q11EdgeS003G036082P07AtanP6 = N3.frac (4774909125683119944221272587848274295436295936189058807693957932651997988428540056240923196495664715100945691900433088881547096721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanP6_exact : (q11EdgeS003G036082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G036082P07AtanP6 = N3.frac (4774909125683119944221272587848274295436295936189058807693957932651997988428540056240923196495664715100945691900433088881547096721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2a15eb2596d869fd
  have hBridge2 : q11EdgeS003G036082P07AtanP5 = N3.frac (1163601463730137200557819661056736275573904168126387150555404961587511027692378972826339521380874301171024601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27784f20ff5f8339
  have hBridge3 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64059039989 : Int) * (-64059039989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4103560604312301120121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P07AtanDown ^ 2) = (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanDown) := pow_two q11EdgeS003G036082P07AtanDown
  have hBridge10 : (q11EdgeS003G036082P07AtanDown ^ 2) = N3.frac (4103560604312301120121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1163601463730137200557819661056736275573904168126387150555404961587511027692378972826339521380874301171024601 : Int) * (4103560604312301120121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4774909125683119944221272587848274295436295936189058807693957932651997988428540056240923196495664715100945691900433088881547096721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P07AtanP5 * (q11EdgeS003G036082P07AtanDown ^ 2)) = N3.frac (4774909125683119944221272587848274295436295936189058807693957932651997988428540056240923196495664715100945691900433088881547096721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4774909125683119944221272587848274295436295936189058807693957932651997988428540056240923196495664715100945691900433088881547096721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4774909125683119944221272587848274295436295936189058807693957932651997988428540056240923196495664715100945691900433088881547096721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P07AtanP5 * (q11EdgeS003G036082P07AtanDown ^ 2)) = q11EdgeS003G036082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P07AtanDown ^ 2) 5 q11EdgeS003G036082P07AtanP5 q11EdgeS003G036082P07AtanP6 q11EdgeS003G036082P07AtanP5_exact hBridge19
def q11EdgeS003G036082P07AtanSeries : QI := ⟨((-1285393884823309929688120819182406193473961695084616625168669333164456113958397775972712828776957522866556947647239465730288574007713914960780142276725467937003 : Rat) / (6435 * 2 ^ 520)), ((-1285393884803221174949503729457218240637832002159427025686083481219298116846695548209680755134990688783991394845270236138627795713936226626285336653763612346133 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G036082P07AtanShifted : QI := ⟨((854055061961318696858639151226448959784026750962012986305514554835410438981176626955834032112639813631249357230970950671845778265767603009562013545083321138714727141466728709 : Rat) / (613689422607421875 * 2 ^ 520)), ((170811012392646901961005184985368874247341924722932267636147738619505356729844885669925075901031166927571852655868976885587955800699903086257442946812512004009748348368317183 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G036082P07AtanPositive : QI := ⟨((490942501277653010323936775810785367379213298532265634017788899285426561961146590118892236890394185972047485229783968668990021783863871068231236252576486400089820786835854593 : Rat) / (122737884521484375 * 2 ^ 520)), ((2454712506390180864576602787035228084815516803163519322236425680472392715433943241965101842334418991247184253719352373726677087563231692291353538974798057133932203072072947451 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G036082P07AtanValue : QI := ⟨((640654797887 : Rat) / 549755813888), ((10010231217 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_e8e00f63c1b09915 : q11EdgeS003G036082P07AtanSeries.lo = N3.frac (-1285393884823309929688120819182406193473961695084616625168669333164456113958397775972712828776957522866556947647239465730288574007713914960780142276725467937003) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8bb43aef8e8ed939 : q11EdgeS003G036082P07AtanSeries.hi = N3.frac (-1285393884803221174949503729457218240637832002159427025686083481219298116846695548209680755134990688783991394845270236138627795713936226626285336653763612346133) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanSeries_exact : atser q11EdgeS003G036082P07AtanRatio = q11EdgeS003G036082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082P07AtanRatio q11EdgeS003G036082P07AtanDown q11EdgeS003G036082P07AtanUp q11EdgeS003G036082P07AtanH0 q11EdgeS003G036082P07AtanP6 q11EdgeS003G036082P07AtanSeries
    q11EdgeS003G036082P07AtanDown_exact q11EdgeS003G036082P07AtanUp_exact q11EdgeS003G036082P07AtanH0_exact q11EdgeS003G036082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P07AtanDown = N3.frac (-64059039989) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082P07AtanUp = N3.frac (-16014759997) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G036082P07AtanH0 = N3.frac (1276770377887263722435313127466229869814176310102748452985810315396146849410628957415862450266757654200573484655787306827739) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_316e2f6538796618
  have hBridge7 : q11EdgeS003G036082P07AtanP6 = N3.frac (4774909125683119944221272587848274295436295936189058807693957932651997988428540056240923196495664715100945691900433088881547096721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2a15eb2596d869fd
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-64059039989 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64059039988 rfl
  have hBridge11 : q11EdgeS003G036082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-64059039989 : Int) * (1276770377887263722435313127466229869814176310102748452985810315396146849410628957415862450266757654200573484655787306827739 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-81788684693850868129272720098095873477492584247968427848625909443530473402911841464744110804561752287806370680298156988356745335454871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanH0) = N3.frac (-81788684693850868129272720098095873477492584247968427848625909443530473402911841464744110804561752287806370680298156988356745335454871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G036082P07AtanDown) = N3.frac (64059039989) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-64059039989) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (64059039989 : Int) * (4774909125683119944221272587848274295436295936189058807693957932651997988428540056240923196495664715100945691900433088881547096721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (305876094625976007449153950169442118555994481578373110426339912081438107961491406731625608062593490649787772249167116647081816753037389776069 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G036082P07AtanDown) * q11EdgeS003G036082P07AtanP6) = N3.frac (305876094625976007449153950169442118555994481578373110426339912081438107961491406731625608062593490649787772249167116647081816753037389776069) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (305876094625976007449153950169442118555994481578373110426339912081438107961491406731625608062593490649787772249167116647081816753037389776069 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (305876094625976007449153950169442118555994481578373110426339912081438107961491406731625608062593490649787772249167116647081816753037389776069 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G036082P07AtanDown) * q11EdgeS003G036082P07AtanP6) / (13 : Rat)) = N3.frac (305876094625976007449153950169442118555994481578373110426339912081438107961491406731625608062593490649787772249167116647081816753037389776069) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-81788684693850868129272720098095873477492584247968427848625909443530473402911841464744110804561752287806370680298156988356745335454871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (305876094625976007449153950169442118555994481578373110426339912081438107961491406731625608062593490649787772249167116647081816753037389776069 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1285393884823309929688120819182406193473961695084616625168669333164456113958397775972712828776957522866556947647239465730288574007713914960780142276725467937003 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanH0) - (((-q11EdgeS003G036082P07AtanDown) * q11EdgeS003G036082P07AtanP6) / (13 : Rat))) = N3.frac (-1285393884823309929688120819182406193473961695084616625168669333164456113958397775972712828776957522866556947647239465730288574007713914960780142276725467937003) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-81788684693850868129272720098095873477492584247968427848625909443530473402911841464744110804561752287806370680298156988356745335454871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (305876094625976007449153950169442118555994481578373110426339912081438107961491406731625608062593490649787772249167116647081816753037389776069 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1285393884823309626870787139466158818811551027336919254734132570575076791881884815348985946900464858557204965679683722440394047332268434349781556769709589628693 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanH0) + (((-q11EdgeS003G036082P07AtanDown) * q11EdgeS003G036082P07AtanP6) / (13 : Rat))) = N3.frac (-1285393884823309626870787139466158818811551027336919254734132570575076791881884815348985946900464858557204965679683722440394047332268434349781556769709589628693) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-16014759997 : Int) * 1099511627776 - (-64059039989 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G036082P07AtanUp - q11EdgeS003G036082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1285393884823309626870787139466158818811551027336919254734132570575076791881884815348985946900464858557204965679683722440394047332268434349781556769709589628693 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1285393884803221174949503729457218240637832002159427025686083481219298116846695548209680755134990688783991394845270236138627795713936226626285336653763612346133 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanH0) + (((-q11EdgeS003G036082P07AtanDown) * q11EdgeS003G036082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P07AtanUp - q11EdgeS003G036082P07AtanDown)) = N3.frac (-1285393884803221174949503729457218240637832002159427025686083481219298116846695548209680755134990688783991394845270236138627795713936226626285336653763612346133) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G036082P07AtanSeries.lo = N3.frac (-1285393884823309929688120819182406193473961695084616625168669333164456113958397775972712828776957522866556947647239465730288574007713914960780142276725467937003) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8e00f63c1b09915
  have hBridge53 : q11EdgeS003G036082P07AtanSeries.hi = N3.frac (-1285393884803221174949503729457218240637832002159427025686083481219298116846695548209680755134990688783991394845270236138627795713936226626285336653763612346133) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bb43aef8e8ed939
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1285393884823309929688120819182406193473961695084616625168669333164456113958397775972712828776957522866556947647239465730288574007713914960780142276725467937003 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1285393884823309929688120819182406193473961695084616625168669333164456113958397775972712828776957522866556947647239465730288574007713914960780142276725467937003 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanH0) - (((-q11EdgeS003G036082P07AtanDown) * q11EdgeS003G036082P07AtanP6) / (13 : Rat))) = q11EdgeS003G036082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1285393884803221174949503729457218240637832002159427025686083481219298116846695548209680755134990688783991394845270236138627795713936226626285336653763612346133 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1285393884803221174949503729457218240637832002159427025686083481219298116846695548209680755134990688783991394845270236138627795713936226626285336653763612346133 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G036082P07AtanDown * q11EdgeS003G036082P07AtanH0) + (((-q11EdgeS003G036082P07AtanDown) * q11EdgeS003G036082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P07AtanUp - q11EdgeS003G036082P07AtanDown)) = q11EdgeS003G036082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9a24c9602a29080d : q11EdgeS003G036082P07AtanShifted.lo = N3.frac (854055061961318696858639151226448959784026750962012986305514554835410438981176626955834032112639813631249357230970950671845778265767603009562013545083321138714727141466728709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a7b0f2a80efdaf8 : q11EdgeS003G036082P07AtanShifted.hi = N3.frac (170811012392646901961005184985368874247341924722932267636147738619505356729844885669925075901031166927571852655868976885587955800699903086257442946812512004009748348368317183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanShifted_exact : atanS q11EdgeS003G036082P07AtanReduced = q11EdgeS003G036082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082P07AtanReduced q11EdgeS003G036082P07AtanRatio q11EdgeS003G036082P07AtanIndex q11EdgeS003G036082P07AtanSeries q11EdgeS003G036082P07AtanShifted
    q11EdgeS003G036082P07AtanIndex_exact q11EdgeS003G036082P07AtanRatio_exact q11EdgeS003G036082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G036082P07AtanSeries.lo = N3.frac (-1285393884823309929688120819182406193473961695084616625168669333164456113958397775972712828776957522866556947647239465730288574007713914960780142276725467937003) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8e00f63c1b09915
  have hBridge9 : q11EdgeS003G036082P07AtanSeries.hi = N3.frac (-1285393884803221174949503729457218240637832002159427025686083481219298116846695548209680755134990688783991394845270236138627795713936226626285336653763612346133) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bb43aef8e8ed939
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1285393884823309929688120819182406193473961695084616625168669333164456113958397775972712828776957522866556947647239465730288574007713914960780142276725467937003 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (854055061961318696858639151226448959784026750962012986305514554835410438981176626955834032112639813631249357230970950671845778265767603009562013545083321138714727141466728709 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G036082P07AtanSeries.lo) = N3.frac (854055061961318696858639151226448959784026750962012986305514554835410438981176626955834032112639813631249357230970950671845778265767603009562013545083321138714727141466728709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1285393884803221174949503729457218240637832002159427025686083481219298116846695548209680755134990688783991394845270236138627795713936226626285336653763612346133 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (170811012392646901961005184985368874247341924722932267636147738619505356729844885669925075901031166927571852655868976885587955800699903086257442946812512004009748348368317183 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G036082P07AtanSeries.hi) = N3.frac (170811012392646901961005184985368874247341924722932267636147738619505356729844885669925075901031166927571852655868976885587955800699903086257442946812512004009748348368317183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G036082P07AtanShifted.lo = N3.frac (854055061961318696858639151226448959784026750962012986305514554835410438981176626955834032112639813631249357230970950671845778265767603009562013545083321138714727141466728709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a24c9602a29080d
  have hBridge21 : q11EdgeS003G036082P07AtanShifted.hi = N3.frac (170811012392646901961005184985368874247341924722932267636147738619505356729844885669925075901031166927571852655868976885587955800699903086257442946812512004009748348368317183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a7b0f2a80efdaf8
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (854055061961318696858639151226448959784026750962012986305514554835410438981176626955834032112639813631249357230970950671845778265767603009562013545083321138714727141466728709 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (854055061961318696858639151226448959784026750962012986305514554835410438981176626955834032112639813631249357230970950671845778265767603009562013545083321138714727141466728709 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G036082P07AtanSeries.lo) = q11EdgeS003G036082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (170811012392646901961005184985368874247341924722932267636147738619505356729844885669925075901031166927571852655868976885587955800699903086257442946812512004009748348368317183 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (170811012392646901961005184985368874247341924722932267636147738619505356729844885669925075901031166927571852655868976885587955800699903086257442946812512004009748348368317183 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G036082P07AtanSeries.hi) = q11EdgeS003G036082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G036082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e2ffc547a52207e0 : q11EdgeS003G036082P07AtanPositive.lo = N3.frac (490942501277653010323936775810785367379213298532265634017788899285426561961146590118892236890394185972047485229783968668990021783863871068231236252576486400089820786835854593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c78830d8bbea5619 : q11EdgeS003G036082P07AtanPositive.hi = N3.frac (2454712506390180864576602787035228084815516803163519322236425680472392715433943241965101842334418991247184253719352373726677087563231692291353538974798057133932203072072947451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P07AtanPositive_exact : atanP q11EdgeS003G036082P07AtanMagnitude = q11EdgeS003G036082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082P07AtanMagnitude q11EdgeS003G036082P07AtanReduced q11EdgeS003G036082P07AtanShifted q11EdgeS003G036082P07AtanPositive
    q11EdgeS003G036082P07AtanReduced_exact q11EdgeS003G036082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P07AtanMagnitude = N3.frac (11867543658761876003) (5093962053906250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5093962053906250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5093962053906249999 rfl
  have hInt7 : (1 : Int) * 5093962053906250000 < (11867543658761876003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6773581604855626002 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082P07AtanShifted.lo = N3.frac (854055061961318696858639151226448959784026750962012986305514554835410438981176626955834032112639813631249357230970950671845778265767603009562013545083321138714727141466728709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a24c9602a29080d
  have hBridge24 : q11EdgeS003G036082P07AtanShifted.hi = N3.frac (170811012392646901961005184985368874247341924722932267636147738619505356729844885669925075901031166927571852655868976885587955800699903086257442946812512004009748348368317183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a7b0f2a80efdaf8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (170811012392646901961005184985368874247341924722932267636147738619505356729844885669925075901031166927571852655868976885587955800699903086257442946812512004009748348368317183 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (490942501277653010323936775810785367379213298532265634017788899285426561961146590118892236890394185972047485229783968668990021783863871068231236252576486400089820786835854593 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P07AtanShifted.hi) = N3.frac (490942501277653010323936775810785367379213298532265634017788899285426561961146590118892236890394185972047485229783968668990021783863871068231236252576486400089820786835854593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (854055061961318696858639151226448959784026750962012986305514554835410438981176626955834032112639813631249357230970950671845778265767603009562013545083321138714727141466728709 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2454712506390180864576602787035228084815516803163519322236425680472392715433943241965101842334418991247184253719352373726677087563231692291353538974798057133932203072072947451 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P07AtanShifted.lo) = N3.frac (2454712506390180864576602787035228084815516803163519322236425680472392715433943241965101842334418991247184253719352373726677087563231692291353538974798057133932203072072947451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082P07AtanPositive.lo = N3.frac (490942501277653010323936775810785367379213298532265634017788899285426561961146590118892236890394185972047485229783968668990021783863871068231236252576486400089820786835854593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2ffc547a52207e0
  have hBridge46 : q11EdgeS003G036082P07AtanPositive.hi = N3.frac (2454712506390180864576602787035228084815516803163519322236425680472392715433943241965101842334418991247184253719352373726677087563231692291353538974798057133932203072072947451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c78830d8bbea5619
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (490942501277653010323936775810785367379213298532265634017788899285426561961146590118892236890394185972047485229783968668990021783863871068231236252576486400089820786835854593 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (490942501277653010323936775810785367379213298532265634017788899285426561961146590118892236890394185972047485229783968668990021783863871068231236252576486400089820786835854593 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P07AtanShifted.hi) = q11EdgeS003G036082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2454712506390180864576602787035228084815516803163519322236425680472392715433943241965101842334418991247184253719352373726677087563231692291353538974798057133932203072072947451 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2454712506390180864576602787035228084815516803163519322236425680472392715433943241965101842334418991247184253719352373726677087563231692291353538974798057133932203072072947451 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P07AtanShifted.lo) = q11EdgeS003G036082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082P07AtanValue_exact : atanI q11EdgeS003G036082P07AtanArgument = q11EdgeS003G036082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082P07AtanArgument q11EdgeS003G036082P07AtanMagnitude q11EdgeS003G036082P07AtanPositive q11EdgeS003G036082P07AtanValue
    q11EdgeS003G036082P07AtanMagnitude_exact q11EdgeS003G036082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P07AtanArgument = N3.frac (11867543658761876003) (5093962053906250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5093962053906250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5093962053906249999 rfl
  have hInt7 : (0 : Int) * 5093962053906250000 ≤ (11867543658761876003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11867543658761876003 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P07AtanPositive.lo = N3.frac (490942501277653010323936775810785367379213298532265634017788899285426561961146590118892236890394185972047485229783968668990021783863871068231236252576486400089820786835854593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2ffc547a52207e0
  have hBridge10 : q11EdgeS003G036082P07AtanPositive.hi = N3.frac (2454712506390180864576602787035228084815516803163519322236425680472392715433943241965101842334418991247184253719352373726677087563231692291353538974798057133932203072072947451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c78830d8bbea5619
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1281309595774 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (490942501277653010323936775810785367379213298532265634017788899285426561961146590118892236890394185972047485229783968668990021783863871068231236252576486400089820786835854593 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15401522532890409691671561773285774594124641054657609898016697789987910553235419028657247151942206490582832535665856770726998728544631143614597490838257142011596069475975168 rfl
  have hInt13 : (490942501277653010323936775810785367379213298532265634017788899285426561961146590118892236890394185972047485229783968668990021783863871068231236252576486400089820786835854593 : Int) * 1099511627776 < ((1281309595774 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 405883848703343048979025952208426236296157190271084828508482901283984509044046196184819613730401658534736283711551124368159262188910818942348784009914434057988403930524024831 rfl
  have hBridge14 : (rdn q11EdgeS003G036082P07AtanPositive.lo) = N3.frac (1281309595774) 1099511627776 := root129_rdn_cert (1281309595774 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1281309595776 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2454712506390180864576602787035228084815516803163519322236425680472392715433943241965101842334418991247184253719352373726677087563231692291353538974798057133932203072072947451 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77039379259545031257763509492813049932035761026490545393144787841718785348124903373895166685470288051785349837449312941646362215134127570751941635047443400714298463119998975 rfl
  have hInt17 : (2454712506390180864576602787035228084815516803163519322236425680472392715433943241965101842334418991247184253719352373726677087563231692291353538974798057133932203072072947451 : Int) * 1099511627776 ≤ (1281309595776 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2029387476921622262095724060415747004519373395602221646639353207528143312638283172693489137726249037074810231398635592752784942372143122859064965868716012599285701536880001024 rfl
  have hBridge18 : (rup q11EdgeS003G036082P07AtanPositive.hi) = N3.frac (1281309595776) 1099511627776 := root129_rup_cert (1281309595776 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082P07AtanValue.lo = N3.frac (640654797887) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G036082P07AtanValue.hi = N3.frac (10010231217) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281309595774 : Int) * 549755813888 = (640654797887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082P07AtanPositive.lo) = q11EdgeS003G036082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1281309595776 : Int) * 8589934592 = (10010231217 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082P07AtanPositive.hi) = q11EdgeS003G036082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082P07 : EV := ⟨⟨((-43012101935 : Rat) / 137438953472), ((-172048407737 : Rat) / 549755813888)⟩, ⟨((503371172243 : Rat) / 2199023255552), ((503371172249 : Rat) / 2199023255552)⟩, ⟨((640654797887 : Rat) / 549755813888), ((10010231217 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS003G036082P07AtU_exact : edge q11EdgeS003G036082P07U q11EdgeS003G036082Y = q11EdgeS003G036082P07 := by
  refine q11Edge082_exact q11EdgeS003G036082P07U q11EdgeS003G036082Y q11EdgeS003G036082P07LogArgument q11EdgeS003G036082P07AtanArgument q11EdgeS003G036082P07LogValue q11EdgeS003G036082P07AtanValue q11EdgeS003G036082P07
    q11EdgeS003G036082P07LogArgument_exact q11EdgeS003G036082P07AtanArgument_exact q11EdgeS003G036082P07LogValue_exact q11EdgeS003G036082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P07U = N3.frac (11867543658761876003) (10272312747991000625) := rfl
  have hBridge5 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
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
  have hInt17 : 0 < (10272312747991000625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10272312747991000624 rfl
  have hInt18 : (0 : Int) * 10272312747991000625 ≤ (11867543658761876003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11867543658761876003 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082P07LogValue.lo = N3.frac (503371172243) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G036082P07LogValue.hi = N3.frac (503371172249) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (503371172243 : Int) * (2199023255552 : Int) = (503371172243 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.lo) = N3.frac (503371172243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (503371172249 : Int) * (2199023255552 : Int) = (503371172249 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.hi) = N3.frac (503371172249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082P07AtanValue.lo = N3.frac (640654797887) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G036082P07AtanValue.hi = N3.frac (10010231217) (8589934592) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((503371172243 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1695652083309 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1695652083309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (10272312747991000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22589054621135481541985566720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11867543658761876003 : Int) * (-1695652083309 : Int) * (22589054621135481541985566720000 : Int) = (-20123225128740087236032083933927 : Int) * 10272312747991000625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.lo) - (1 : Rat))) = N3.frac (-20123225128740087236032083933927) (22589054621135481541985566720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (640654797887 : Int) * (564726365528387038549639168 : Int) = (326347123008935599259609375 : Int) * 16435700396785601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082P07AtanValue.lo) = N3.frac (326347123008935599259609375) (564726365528387038549639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22589054621135481541985566720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22589054621135481541985566720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20123225128740087236032083933927 : Int) * 564726365528387038549639168 + (326347123008935599259609375 : Int) * 22589054621135481541985566720000) * (22589054621135481541985566720000 : Int) = (-7069340208382663265647708933927 : Int) * 22589054621135481541985566720000 * 564726365528387038549639168 := rfl
  have hBridge57 : ((q11EdgeS003G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P07AtanValue.lo)) = N3.frac (-7069340208382663265647708933927) (22589054621135481541985566720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((503371172249 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1695652083303 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1695652083303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (10272312747991000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22589054621135481541985566720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11867543658761876003 : Int) * (-1695652083303 : Int) * (22589054621135481541985566720000 : Int) = (-20123225128668881974079512677909 : Int) * 10272312747991000625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.hi) - (1 : Rat))) = N3.frac (-20123225128668881974079512677909) (22589054621135481541985566720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8823849461381047477338112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (10010231217 : Int) * (8823849461381047477338112 : Int) = (5099173797022578054140625 : Int) * 16435700396785601 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082P07AtanValue.hi) = N3.frac (5099173797022578054140625) (8823849461381047477338112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22589054621135481541985566720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8823849461381047477338112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22589054621135481541985566720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20123225128668881974079512677909 : Int) * 8823849461381047477338112 + (5099173797022578054140625 : Int) * 22589054621135481541985566720000) * (22589054621135481541985566720000 : Int) = (-7069340208291082155479512677909 : Int) * 22589054621135481541985566720000 * 8823849461381047477338112 := rfl
  have hBridge77 : ((q11EdgeS003G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P07AtanValue.hi)) = N3.frac (-7069340208291082155479512677909) (22589054621135481541985566720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22589054621135481541985566720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-344096815480 : Int) * 22589054621135481541985566720000 ≤ (-7069340208382663265647708933927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15347972723161071567935423643648 rfl
  have hInt80 : (-7069340208382663265647708933927 : Int) * 1099511627776 < ((-344096815480 : Int)+1) * 22589054621135481541985566720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7241081897974409974050143076351 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P07AtanValue.lo))) = N3.frac (-344096815480) 1099511627776 := root129_rdn_cert (-344096815480 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22589054621135481541985566720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-344096815474 : Int)-1) * 22589054621135481541985566720000 < (-7069340208291082155479512677909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3097195132050314458187605999615 rfl
  have hInt84 : (-7069340208291082155479512677909 : Int) * 1099511627776 ≤ (-344096815474 : Int) * 22589054621135481541985566720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19491859489085167083797960720384 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P07AtanValue.hi))) = N3.frac (-344096815474) 1099511627776 := root129_rup_cert (-344096815474 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082P07.g.lo = N3.frac (-43012101935) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-344096815480 : Int) * 137438953472 = (-43012101935 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P07AtanValue.lo))) = q11EdgeS003G036082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082P07.g.hi = N3.frac (-172048407737) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-344096815474 : Int) * 549755813888 = (-172048407737 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P07AtanValue.hi))) = q11EdgeS003G036082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082P07.l.lo = N3.frac (503371172243) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (503371172243 : Int) * 2199023255552 = (503371172243 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.lo) = q11EdgeS003G036082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082P07.l.hi = N3.frac (503371172249) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (503371172249 : Int) * 2199023255552 = (503371172249 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P07LogValue.hi) = q11EdgeS003G036082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082P07.a.lo = N3.frac (640654797887) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (640654797887 : Int) * 549755813888 = (640654797887 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G036082P07AtanValue.lo = q11EdgeS003G036082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082P07.a.hi = N3.frac (10010231217) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (10010231217 : Int) * 8589934592 = (10010231217 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS003G036082P07AtanValue.hi = q11EdgeS003G036082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082P07_exact : edge (q11EdgeS003G036082X - pinnedEdge 7) q11EdgeS003G036082Y = q11EdgeS003G036082P07 := by
  rw [q11EdgeS003G036082P07U_exact]
  exact q11EdgeS003G036082P07AtU_exact

end Li2Lean.P0.Q11Data
end
