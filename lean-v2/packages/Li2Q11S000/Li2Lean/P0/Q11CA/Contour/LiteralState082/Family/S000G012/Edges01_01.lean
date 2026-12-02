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
def q11EdgeS000G012082P01U : Rat := ((1269594826113511286903 : Rat) / 625057452182956422500)
def q11EdgeS000G012082P01LogArgument : Rat := ((1612059325614598070622341790010375179331409 : Rat) / 390696818529448854583243992533998506250000)
def q11EdgeS000G012082P01AtanArgument : Rat := ((1269594826113511286903 : Rat) / 13722358412500000000)
theorem q11EdgeS000G012082P01U_exact : q11EdgeS000G012082X - pinnedEdge 1 = q11EdgeS000G012082P01U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 32 - (12 : Int) * 1250114904365912845000) * (625057452182956422500 : Int) = (1269594826113511286903 : Int) * 1250114904365912845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G012082X - pinnedEdge 1) = N3.frac (1269594826113511286903) (625057452182956422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082P01U = N3.frac (1269594826113511286903) (625057452182956422500) := rfl
  have hInt9 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1269594826113511286903 : Int) * 625057452182956422500 = (1269594826113511286903 : Int) * 625057452182956422500 := rfl
  have hBridge12 : (q11EdgeS000G012082X - pinnedEdge 1) = q11EdgeS000G012082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082P01LogArgument_exact : q11EdgeS000G012082P01U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082P01LogArgument := by
  have hBridge1 : q11EdgeS000G012082P01U = N3.frac (1269594826113511286903) (625057452182956422500) := rfl
  have hInt2 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269594826113511286903 : Int) * (1269594826113511286903 : Int) * (390696818529448854583243992533998506250000 : Int) = (1611871022494196961102185540010375179331409 : Int) * 625057452182956422500 * 625057452182956422500 := rfl
  have hBridge6 : (q11EdgeS000G012082P01U * q11EdgeS000G012082P01U) = N3.frac (1611871022494196961102185540010375179331409) (390696818529448854583243992533998506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01U ^ 2) = (q11EdgeS000G012082P01U * q11EdgeS000G012082P01U) := pow_two q11EdgeS000G012082P01U
  have hBridge8 : (q11EdgeS000G012082P01U ^ 2) = N3.frac (1611871022494196961102185540010375179331409) (390696818529448854583243992533998506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt10 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5488943365000000 : Int) * (5488943365000000 : Int) * (62511490964711816733319038805439761 : Int) = (30128499264177523225000000000000 : Int) * 250022980873182569 * 250022980873182569 := rfl
  have hBridge14 : (q11EdgeS000G012082Y * q11EdgeS000G012082Y) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G012082Y ^ 2) = (q11EdgeS000G012082Y * q11EdgeS000G012082Y) := pow_two q11EdgeS000G012082Y
  have hBridge16 : (q11EdgeS000G012082Y ^ 2) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := hBridge15.trans hBridge14
  have hInt17 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1611871022494196961102185540010375179331409 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 390696818529448854583243992533998506250000) * (390696818529448854583243992533998506250000 : Int) = (1612059325614598070622341790010375179331409 : Int) * 390696818529448854583243992533998506250000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082P01U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (1612059325614598070622341790010375179331409) (390696818529448854583243992533998506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082P01LogArgument = N3.frac (1612059325614598070622341790010375179331409) (390696818529448854583243992533998506250000) := rfl
  have hInt23 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1612059325614598070622341790010375179331409 : Int) * 390696818529448854583243992533998506250000 = (1612059325614598070622341790010375179331409 : Int) * 390696818529448854583243992533998506250000 := rfl
  have hBridge26 : ((q11EdgeS000G012082P01U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082P01AtanArgument_exact : q11EdgeS000G012082P01U / q11EdgeS000G012082Y = q11EdgeS000G012082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G012082P01U = N3.frac (1269594826113511286903) (625057452182956422500) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13722358412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1269594826113511286903 : Int) * 250022980873182569 * (13722358412500000000 : Int) = (1269594826113511286903 : Int) * 625057452182956422500 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082P01U / q11EdgeS000G012082Y) = N3.frac (1269594826113511286903) (13722358412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082P01AtanArgument = N3.frac (1269594826113511286903) (13722358412500000000) := rfl
  have hInt10 : (13722358412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13722358412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1269594826113511286903 : Int) * 13722358412500000000 = (1269594826113511286903 : Int) * 13722358412500000000 := rfl
  have hBridge13 : (q11EdgeS000G012082P01U / q11EdgeS000G012082Y) = q11EdgeS000G012082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082P01LogK : Int := 2
def q11EdgeS000G012082P01LogDown : Rat := ((567088689079 : Rat) / 549755813888)
def q11EdgeS000G012082P01LogUp : Rat := ((1134177378159 : Rat) / 1099511627776)
def q11EdgeS000G012082P01LogY : Rat := ((17332875191 : Rat) / 1116844502967)
theorem q11EdgeS000G012082P01LogK_exact : logRed q11EdgeS000G012082P01LogArgument = q11EdgeS000G012082P01LogK := by
  have hBridge1 : q11EdgeS000G012082P01LogArgument = N3.frac (1612059325614598070622341790010375179331409) (390696818529448854583243992533998506250000) := rfl
  have hInt2 : (390696818529448854583243992533998506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-192229176123035372190910089859325165600511 : Int) * 1612059325614598070622341790010375179331409 + (793159353564054080832743013704053755589675 : Int) * 390696818529448854583243992533998506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082P01LogArgument.num = (1612059325614598070622341790010375179331409 : Int) ∧ q11EdgeS000G012082P01LogArgument.den = (390696818529448854583243992533998506250000 : Nat) := N3.canonical hInt2 (-192229176123035372190910089859325165600511) (793159353564054080832743013704053755589675) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1612059325614598070622341790010375179331409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1612059325614598070622341790010375179331409 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1612059325614598070622341790010375179331409 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390696818529448854583243992533998506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390696818529448854583243992533998506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390696818529448854583243992533998506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1612059325614598070622341790010375179331409 : Int) * 1 * (1562787274117795418332975970135994025000000 : Int) = (1612059325614598070622341790010375179331409 : Int) * 390696818529448854583243992533998506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082P01LogArgument / pow2z (2 : Int)) = N3.frac (1612059325614598070622341790010375179331409) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1612059325614598070622341790010375179331409 : Int) * 3 ≤ (4 : Int) * 1562787274117795418332975970135994025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1414971119627387461464878510512850562005773 rfl
  have hBridge42 : (q11EdgeS000G012082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt45 : (2 : Int) * 1562787274117795418332975970135994025000000 ≤ (1612059325614598070622341790010375179331409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1710603428608203375201073429759137487994227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G012082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G012082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1612059325614598070622341790010375179331409 : Int) - (Nat.log2 390696818529448854583243992533998506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G012082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G012082P01LogDown_exact : rdn (q11EdgeS000G012082P01LogArgument / pow2z q11EdgeS000G012082P01LogK) = q11EdgeS000G012082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G012082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P01LogArgument = N3.frac (1612059325614598070622341790010375179331409) (390696818529448854583243992533998506250000) := rfl
  have hInt10 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612059325614598070622341790010375179331409 : Int) * 1 * (1562787274117795418332975970135994025000000 : Int) = (1612059325614598070622341790010375179331409 : Int) * 390696818529448854583243992533998506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P01LogArgument / pow2z q11EdgeS000G012082P01LogK) = N3.frac (1612059325614598070622341790010375179331409) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562787274117795418332975970135994025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134177378158 : Int) * 1562787274117795418332975970135994025000000 ≤ (1612059325614598070622341790010375179331409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378676242040534044878979375491915003616384 rfl
  have hInt18 : (1612059325614598070622341790010375179331409 : Int) * 1099511627776 < ((1134177378158 : Int)+1) * 1562787274117795418332975970135994025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184111032077261373453996594644079021383615 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082P01LogArgument / pow2z q11EdgeS000G012082P01LogK)) = N3.frac (1134177378158) 1099511627776 := root129_rdn_cert (1134177378158 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P01LogDown = N3.frac (567088689079) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134177378158 : Int) * 549755813888 = (567088689079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082P01LogArgument / pow2z q11EdgeS000G012082P01LogK)) = q11EdgeS000G012082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P01LogUp_exact : rup (q11EdgeS000G012082P01LogArgument / pow2z q11EdgeS000G012082P01LogK) = q11EdgeS000G012082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G012082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P01LogArgument = N3.frac (1612059325614598070622341790010375179331409) (390696818529448854583243992533998506250000) := rfl
  have hInt10 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612059325614598070622341790010375179331409 : Int) * 1 * (1562787274117795418332975970135994025000000 : Int) = (1612059325614598070622341790010375179331409 : Int) * 390696818529448854583243992533998506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P01LogArgument / pow2z q11EdgeS000G012082P01LogK) = N3.frac (1612059325614598070622341790010375179331409) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562787274117795418332975970135994025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134177378159 : Int)-1) * 1562787274117795418332975970135994025000000 < (1612059325614598070622341790010375179331409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378676242040534044878979375491915003616383 rfl
  have hInt18 : (1612059325614598070622341790010375179331409 : Int) * 1099511627776 ≤ (1134177378159 : Int) * 1562787274117795418332975970135994025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1184111032077261373453996594644079021383616 rfl
  have hBridge19 : (rup (q11EdgeS000G012082P01LogArgument / pow2z q11EdgeS000G012082P01LogK)) = N3.frac (1134177378159) 1099511627776 := root129_rup_cert (1134177378159 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P01LogUp = N3.frac (1134177378159) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134177378159 : Int) * 1099511627776 = (1134177378159 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082P01LogArgument / pow2z q11EdgeS000G012082P01LogK)) = q11EdgeS000G012082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P01LogY_exact : logCoordinate q11EdgeS000G012082P01LogDown = q11EdgeS000G012082P01LogY := by
  have hBridge1 : q11EdgeS000G012082P01LogDown = N3.frac (567088689079) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((567088689079 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (17332875191 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082P01LogDown - (1 : Rat)) = N3.frac (17332875191) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((567088689079 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116844502967 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082P01LogDown + (1 : Rat)) = N3.frac (1116844502967) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17332875191 : Int) * 549755813888 * (1116844502967 : Int) = (17332875191 : Int) * 549755813888 * (1116844502967 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082P01LogDown - (1 : Rat)) / (q11EdgeS000G012082P01LogDown + (1 : Rat))) = N3.frac (17332875191) (1116844502967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082P01LogDown = ((q11EdgeS000G012082P01LogDown - (1 : Rat)) / (q11EdgeS000G012082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082P01LogDown = N3.frac (17332875191) (1116844502967) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt23 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17332875191 : Int) * 1116844502967 = (17332875191 : Int) * 1116844502967 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082P01LogDown = q11EdgeS000G012082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082P01LogH0 : Rat := ((1162579632819350901162656611905290755644533992939797526791320376555146556566392183112503596198036492132508897249013481454028 : Rat) / 1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865)
def q11EdgeS000G012082P01LogH1 : Rat := ((310701915068887907491275641343828094490367073927959498197157925797626472801269748507629249651234123 : Rat) / 931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785)
def q11EdgeS000G012082P01LogH2 : Rat := ((149458876869865125823618896888643408668942645118685809323683979447137480288 : Rat) / 747165818352066995130543045462442407908962528221474966370593524640481678065)
def q11EdgeS000G012082P01LogH3 : Rat := ((17117679655653136960776340988241764687492788234135 : Rat) / 119801310581002729363675720461623835066907625527917)
def q11EdgeS000G012082P01LogH4 : Rat := ((1524829104327237671045812 : Rat) / 13720758081883657989833979)
def q11EdgeS000G012082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P01LogP1 : Rat := ((300428562386783286481 : Rat) / 1247341643807605271803089)
def q11EdgeS000G012082P01LogP2 : Rat := ((90257321097789337275843051345043317363361 : Rat) / 1555861176376658822904879486514595260609189941921)
def q11EdgeS000G012082P01LogP3 : Rat := ((27115877222291135259888383908633064712367258515989459236022641 : Rat) / 1940690437278096091248163754447902358205097475899934977585957206858393969)
def q11EdgeS000G012082P01LogP4 : Rat := ((8146384011749448219328818146586700198606372289593524459710438565935058548905216321 : Rat) / 2420704000156160654452994936925838014374793037339756076089392519409128778687556174257711353170241)
def q11EdgeS000G012082P01LogP5 : Rat := ((2447406437300563013827142341548881139722821946221258208180626060895875127387611371979674835200619856401 : Rat) / 3019444906726430999298294893336215394623732532382422644784500870499909913260056058259028634869654669291243344846446674449)
def q11EdgeS000G012082P01LogP6 : Rat := ((735270797534367213208341718720539574020714519015723967073453012681672023758050722006265662385617232859826738389125064614881 : Rat) / 3766279373342647818782119020101627663698038579218401105965106148120478844054941480543796715737941914668213675491788435767198126181821434015572961)
theorem q11EdgeS000G012082P01LogH6_exact : hsum (q11EdgeS000G012082P01LogY ^ 2) 6 0 = q11EdgeS000G012082P01LogH6 := by
  have hBridge1 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt2 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge6 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge8 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082P01LogH5_exact : hsum (q11EdgeS000G012082P01LogY ^ 2) 5 1 = q11EdgeS000G012082P01LogH5 := by
  have hBridge1 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt2 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge6 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge8 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (300428562386783286481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1247341643807605271803089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH6)) = q11EdgeS000G012082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P01LogY ^ 2) 5 0 q11EdgeS000G012082P01LogH6 q11EdgeS000G012082P01LogH5 q11EdgeS000G012082P01LogH6_exact hBridge32
theorem q11EdgeS000G012082P01LogH4_exact : hsum (q11EdgeS000G012082P01LogY ^ 2) 4 2 = q11EdgeS000G012082P01LogH4 := by
  have hBridge1 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt2 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge6 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge8 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P01LogH4 = N3.frac (1524829104327237671045812) (13720758081883657989833979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13720758081883657989833979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (300428562386783286481 : Int) * (1 : Int) * (13720758081883657989833979 : Int) = (300428562386783286481 : Int) * 1247341643807605271803089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH5) = N3.frac (300428562386783286481) (13720758081883657989833979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13720758081883657989833979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13720758081883657989833979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13720758081883657989833979 + (300428562386783286481 : Int) * 9) * (13720758081883657989833979 : Int) = (1524829104327237671045812 : Int) * 9 * 13720758081883657989833979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH5)) = N3.frac (1524829104327237671045812) (13720758081883657989833979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13720758081883657989833979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13720758081883657989833979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1524829104327237671045812 : Int) * 13720758081883657989833979 = (1524829104327237671045812 : Int) * 13720758081883657989833979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH5)) = q11EdgeS000G012082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P01LogY ^ 2) 4 1 q11EdgeS000G012082P01LogH5 q11EdgeS000G012082P01LogH4 q11EdgeS000G012082P01LogH5_exact hBridge32
theorem q11EdgeS000G012082P01LogH3_exact : hsum (q11EdgeS000G012082P01LogY ^ 2) 3 3 = q11EdgeS000G012082P01LogH3 := by
  have hBridge1 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt2 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge6 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge8 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P01LogH3 = N3.frac (17117679655653136960776340988241764687492788234135) (119801310581002729363675720461623835066907625527917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P01LogH4 = N3.frac (1524829104327237671045812) (13720758081883657989833979) := rfl
  have hInt19 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13720758081883657989833979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17114472940143247051953674351660547866701089361131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (300428562386783286481 : Int) * (1524829104327237671045812 : Int) * (17114472940143247051953674351660547866701089361131 : Int) = (458102215698558403238090940173831541671267572 : Int) * 1247341643807605271803089 * 13720758081883657989833979 := rfl
  have hBridge23 : ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH4) = N3.frac (458102215698558403238090940173831541671267572) (17114472940143247051953674351660547866701089361131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17114472940143247051953674351660547866701089361131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119801310581002729363675720461623835066907625527917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17114472940143247051953674351660547866701089361131 + (458102215698558403238090940173831541671267572 : Int) * 7) * (119801310581002729363675720461623835066907625527917 : Int) = (17117679655653136960776340988241764687492788234135 : Int) * 7 * 17114472940143247051953674351660547866701089361131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH4)) = N3.frac (17117679655653136960776340988241764687492788234135) (119801310581002729363675720461623835066907625527917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119801310581002729363675720461623835066907625527917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119801310581002729363675720461623835066907625527917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17117679655653136960776340988241764687492788234135 : Int) * 119801310581002729363675720461623835066907625527917 = (17117679655653136960776340988241764687492788234135 : Int) * 119801310581002729363675720461623835066907625527917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH4)) = q11EdgeS000G012082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P01LogY ^ 2) 3 2 q11EdgeS000G012082P01LogH4 q11EdgeS000G012082P01LogH3 q11EdgeS000G012082P01LogH4_exact hBridge32
theorem q11EdgeS000G012082P01LogH2_exact : hsum (q11EdgeS000G012082P01LogY ^ 2) 2 4 = q11EdgeS000G012082P01LogH2 := by
  have hBridge1 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt2 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge6 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge8 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P01LogH2 = N3.frac (149458876869865125823618896888643408668942645118685809323683979447137480288) (747165818352066995130543045462442407908962528221474966370593524640481678065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P01LogH3 = N3.frac (17117679655653136960776340988241764687492788234135) (119801310581002729363675720461623835066907625527917) := rfl
  have hInt19 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119801310581002729363675720461623835066907625527917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149433163670413399026108609092488481581792505644294993274118704928096335613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (300428562386783286481 : Int) * (17117679655653136960776340988241764687492788234135 : Int) * (149433163670413399026108609092488481581792505644294993274118704928096335613 : Int) = (5142639890345359502057559230985417430027894878163209913054903808228935 : Int) * 1247341643807605271803089 * 119801310581002729363675720461623835066907625527917 := rfl
  have hBridge23 : ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH3) = N3.frac (5142639890345359502057559230985417430027894878163209913054903808228935) (149433163670413399026108609092488481581792505644294993274118704928096335613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149433163670413399026108609092488481581792505644294993274118704928096335613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (747165818352066995130543045462442407908962528221474966370593524640481678065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149433163670413399026108609092488481581792505644294993274118704928096335613 + (5142639890345359502057559230985417430027894878163209913054903808228935 : Int) * 5) * (747165818352066995130543045462442407908962528221474966370593524640481678065 : Int) = (149458876869865125823618896888643408668942645118685809323683979447137480288 : Int) * 5 * 149433163670413399026108609092488481581792505644294993274118704928096335613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH3)) = N3.frac (149458876869865125823618896888643408668942645118685809323683979447137480288) (747165818352066995130543045462442407908962528221474966370593524640481678065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (747165818352066995130543045462442407908962528221474966370593524640481678065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (747165818352066995130543045462442407908962528221474966370593524640481678065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149458876869865125823618896888643408668942645118685809323683979447137480288 : Int) * 747165818352066995130543045462442407908962528221474966370593524640481678065 = (149458876869865125823618896888643408668942645118685809323683979447137480288 : Int) * 747165818352066995130543045462442407908962528221474966370593524640481678065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH3)) = q11EdgeS000G012082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P01LogY ^ 2) 2 3 q11EdgeS000G012082P01LogH3 q11EdgeS000G012082P01LogH2 q11EdgeS000G012082P01LogH3_exact hBridge32
theorem q11EdgeS000G012082P01LogH1_exact : hsum (q11EdgeS000G012082P01LogY ^ 2) 1 5 = q11EdgeS000G012082P01LogH1 := by
  have hBridge1 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt2 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge6 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge8 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P01LogH1 = N3.frac (310701915068887907491275641343828094490367073927959498197157925797626472801269748507629249651234123) (931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P01LogH2 = N3.frac (149458876869865125823618896888643408668942645118685809323683979447137480288) (747165818352066995130543045462442407908962528221474966370593524640481678065) := rfl
  have hInt19 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (747165818352066995130543045462442407908962528221474966370593524640481678065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (300428562386783286481 : Int) * (149458876869865125823618896888643408668942645118685809323683979447137480288 : Int) * (931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785 : Int) = (44901715513956836474624438345549312268634136024135099019219140121612869700039477889625994386528 : Int) * 1247341643807605271803089 * 747165818352066995130543045462442407908962528221474966370593524640481678065 := rfl
  have hBridge23 : ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH2) = N3.frac (44901715513956836474624438345549312268634136024135099019219140121612869700039477889625994386528) (931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785 + (44901715513956836474624438345549312268634136024135099019219140121612869700039477889625994386528 : Int) * 3) * (931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785 : Int) = (310701915068887907491275641343828094490367073927959498197157925797626472801269748507629249651234123 : Int) * 3 * 931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH2)) = N3.frac (310701915068887907491275641343828094490367073927959498197157925797626472801269748507629249651234123) (931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (310701915068887907491275641343828094490367073927959498197157925797626472801269748507629249651234123 : Int) * 931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785 = (310701915068887907491275641343828094490367073927959498197157925797626472801269748507629249651234123 : Int) * 931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH2)) = q11EdgeS000G012082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P01LogY ^ 2) 1 4 q11EdgeS000G012082P01LogH2 q11EdgeS000G012082P01LogH1 q11EdgeS000G012082P01LogH2_exact hBridge32
theorem q11EdgeS000G012082P01LogH0_exact : hsum (q11EdgeS000G012082P01LogY ^ 2) 0 6 = q11EdgeS000G012082P01LogH0 := by
  have hBridge1 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt2 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge6 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge8 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P01LogH0 = N3.frac (1162579632819350901162656611905290755644533992939797526791320376555146556566392183112503596198036492132508897249013481454028) (1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P01LogH1 = N3.frac (310701915068887907491275641343828094490367073927959498197157925797626472801269748507629249651234123) (931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785) := rfl
  have hInt19 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (300428562386783286481 : Int) * (310701915068887907491275641343828094490367073927959498197157925797626472801269748507629249651234123 : Int) * (1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865 : Int) = (93343729674966432813077970847828714396967972564808549287541412681239961270600682777571773219444455380209483131511791163 : Int) * 1247341643807605271803089 * 931971040060121851964403050716447635534295319375806089294416119972514579794709127089218870970542785 := rfl
  have hBridge23 : ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH1) = N3.frac (93343729674966432813077970847828714396967972564808549287541412681239961270600682777571773219444455380209483131511791163) (1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865 + (93343729674966432813077970847828714396967972564808549287541412681239961270600682777571773219444455380209483131511791163 : Int) * 1) * (1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865 : Int) = (1162579632819350901162656611905290755644533992939797526791320376555146556566392183112503596198036492132508897249013481454028 : Int) * 1 * 1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH1)) = N3.frac (1162579632819350901162656611905290755644533992939797526791320376555146556566392183112503596198036492132508897249013481454028) (1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1162579632819350901162656611905290755644533992939797526791320376555146556566392183112503596198036492132508897249013481454028 : Int) * 1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865 = (1162579632819350901162656611905290755644533992939797526791320376555146556566392183112503596198036492132508897249013481454028 : Int) * 1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P01LogY ^ 2) * q11EdgeS000G012082P01LogH1)) = q11EdgeS000G012082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P01LogY ^ 2) 0 5 q11EdgeS000G012082P01LogH1 q11EdgeS000G012082P01LogH0 q11EdgeS000G012082P01LogH1_exact hBridge32
theorem q11EdgeS000G012082P01LogP0_exact : (q11EdgeS000G012082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P01LogP0 := by
  have hBridge1 : q11EdgeS000G012082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082P01LogP1_exact : (q11EdgeS000G012082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P01LogP1 := by
  have hBridge1 : q11EdgeS000G012082P01LogP1 = N3.frac (300428562386783286481) (1247341643807605271803089) := rfl
  have hBridge2 : q11EdgeS000G012082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt4 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge8 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge10 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (300428562386783286481 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1 * 1247341643807605271803089 := rfl
  have hBridge15 : (q11EdgeS000G012082P01LogP0 * (q11EdgeS000G012082P01LogY ^ 2)) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300428562386783286481 : Int) * 1247341643807605271803089 = (300428562386783286481 : Int) * 1247341643807605271803089 := rfl
  have hBridge19 : (q11EdgeS000G012082P01LogP0 * (q11EdgeS000G012082P01LogY ^ 2)) = q11EdgeS000G012082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P01LogY ^ 2) 0 q11EdgeS000G012082P01LogP0 q11EdgeS000G012082P01LogP1 q11EdgeS000G012082P01LogP0_exact hBridge19
theorem q11EdgeS000G012082P01LogP2_exact : (q11EdgeS000G012082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P01LogP2 := by
  have hBridge1 : q11EdgeS000G012082P01LogP2 = N3.frac (90257321097789337275843051345043317363361) (1555861176376658822904879486514595260609189941921) := rfl
  have hBridge2 : q11EdgeS000G012082P01LogP1 = N3.frac (300428562386783286481) (1247341643807605271803089) := rfl
  have hBridge3 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt4 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge8 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge10 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge9.trans hBridge8
  have hInt11 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1555861176376658822904879486514595260609189941921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (300428562386783286481 : Int) * (300428562386783286481 : Int) * (1555861176376658822904879486514595260609189941921 : Int) = (90257321097789337275843051345043317363361 : Int) * 1247341643807605271803089 * 1247341643807605271803089 := rfl
  have hBridge15 : (q11EdgeS000G012082P01LogP1 * (q11EdgeS000G012082P01LogY ^ 2)) = N3.frac (90257321097789337275843051345043317363361) (1555861176376658822904879486514595260609189941921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1555861176376658822904879486514595260609189941921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1555861176376658822904879486514595260609189941921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90257321097789337275843051345043317363361 : Int) * 1555861176376658822904879486514595260609189941921 = (90257321097789337275843051345043317363361 : Int) * 1555861176376658822904879486514595260609189941921 := rfl
  have hBridge19 : (q11EdgeS000G012082P01LogP1 * (q11EdgeS000G012082P01LogY ^ 2)) = q11EdgeS000G012082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P01LogY ^ 2) 1 q11EdgeS000G012082P01LogP1 q11EdgeS000G012082P01LogP2 q11EdgeS000G012082P01LogP1_exact hBridge19
theorem q11EdgeS000G012082P01LogP3_exact : (q11EdgeS000G012082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P01LogP3 := by
  have hBridge1 : q11EdgeS000G012082P01LogP3 = N3.frac (27115877222291135259888383908633064712367258515989459236022641) (1940690437278096091248163754447902358205097475899934977585957206858393969) := rfl
  have hBridge2 : q11EdgeS000G012082P01LogP2 = N3.frac (90257321097789337275843051345043317363361) (1555861176376658822904879486514595260609189941921) := rfl
  have hBridge3 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt4 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge8 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge10 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge9.trans hBridge8
  have hInt11 : (1555861176376658822904879486514595260609189941921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1940690437278096091248163754447902358205097475899934977585957206858393969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90257321097789337275843051345043317363361 : Int) * (300428562386783286481 : Int) * (1940690437278096091248163754447902358205097475899934977585957206858393969 : Int) = (27115877222291135259888383908633064712367258515989459236022641 : Int) * 1555861176376658822904879486514595260609189941921 * 1247341643807605271803089 := rfl
  have hBridge15 : (q11EdgeS000G012082P01LogP2 * (q11EdgeS000G012082P01LogY ^ 2)) = N3.frac (27115877222291135259888383908633064712367258515989459236022641) (1940690437278096091248163754447902358205097475899934977585957206858393969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1940690437278096091248163754447902358205097475899934977585957206858393969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1940690437278096091248163754447902358205097475899934977585957206858393969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27115877222291135259888383908633064712367258515989459236022641 : Int) * 1940690437278096091248163754447902358205097475899934977585957206858393969 = (27115877222291135259888383908633064712367258515989459236022641 : Int) * 1940690437278096091248163754447902358205097475899934977585957206858393969 := rfl
  have hBridge19 : (q11EdgeS000G012082P01LogP2 * (q11EdgeS000G012082P01LogY ^ 2)) = q11EdgeS000G012082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P01LogY ^ 2) 2 q11EdgeS000G012082P01LogP2 q11EdgeS000G012082P01LogP3 q11EdgeS000G012082P01LogP2_exact hBridge19
theorem q11EdgeS000G012082P01LogP4_exact : (q11EdgeS000G012082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P01LogP4 := by
  have hBridge1 : q11EdgeS000G012082P01LogP4 = N3.frac (8146384011749448219328818146586700198606372289593524459710438565935058548905216321) (2420704000156160654452994936925838014374793037339756076089392519409128778687556174257711353170241) := rfl
  have hBridge2 : q11EdgeS000G012082P01LogP3 = N3.frac (27115877222291135259888383908633064712367258515989459236022641) (1940690437278096091248163754447902358205097475899934977585957206858393969) := rfl
  have hBridge3 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt4 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge8 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge10 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge9.trans hBridge8
  have hInt11 : (1940690437278096091248163754447902358205097475899934977585957206858393969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2420704000156160654452994936925838014374793037339756076089392519409128778687556174257711353170241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27115877222291135259888383908633064712367258515989459236022641 : Int) * (300428562386783286481 : Int) * (2420704000156160654452994936925838014374793037339756076089392519409128778687556174257711353170241 : Int) = (8146384011749448219328818146586700198606372289593524459710438565935058548905216321 : Int) * 1940690437278096091248163754447902358205097475899934977585957206858393969 * 1247341643807605271803089 := rfl
  have hBridge15 : (q11EdgeS000G012082P01LogP3 * (q11EdgeS000G012082P01LogY ^ 2)) = N3.frac (8146384011749448219328818146586700198606372289593524459710438565935058548905216321) (2420704000156160654452994936925838014374793037339756076089392519409128778687556174257711353170241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2420704000156160654452994936925838014374793037339756076089392519409128778687556174257711353170241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2420704000156160654452994936925838014374793037339756076089392519409128778687556174257711353170241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8146384011749448219328818146586700198606372289593524459710438565935058548905216321 : Int) * 2420704000156160654452994936925838014374793037339756076089392519409128778687556174257711353170241 = (8146384011749448219328818146586700198606372289593524459710438565935058548905216321 : Int) * 2420704000156160654452994936925838014374793037339756076089392519409128778687556174257711353170241 := rfl
  have hBridge19 : (q11EdgeS000G012082P01LogP3 * (q11EdgeS000G012082P01LogY ^ 2)) = q11EdgeS000G012082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P01LogY ^ 2) 3 q11EdgeS000G012082P01LogP3 q11EdgeS000G012082P01LogP4 q11EdgeS000G012082P01LogP3_exact hBridge19
theorem q11EdgeS000G012082P01LogP5_exact : (q11EdgeS000G012082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P01LogP5 := by
  have hBridge1 : q11EdgeS000G012082P01LogP5 = N3.frac (2447406437300563013827142341548881139722821946221258208180626060895875127387611371979674835200619856401) (3019444906726430999298294893336215394623732532382422644784500870499909913260056058259028634869654669291243344846446674449) := rfl
  have hBridge2 : q11EdgeS000G012082P01LogP4 = N3.frac (8146384011749448219328818146586700198606372289593524459710438565935058548905216321) (2420704000156160654452994936925838014374793037339756076089392519409128778687556174257711353170241) := rfl
  have hBridge3 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt4 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge8 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge10 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge9.trans hBridge8
  have hInt11 : (2420704000156160654452994936925838014374793037339756076089392519409128778687556174257711353170241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019444906726430999298294893336215394623732532382422644784500870499909913260056058259028634869654669291243344846446674449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8146384011749448219328818146586700198606372289593524459710438565935058548905216321 : Int) * (300428562386783286481 : Int) * (3019444906726430999298294893336215394623732532382422644784500870499909913260056058259028634869654669291243344846446674449 : Int) = (2447406437300563013827142341548881139722821946221258208180626060895875127387611371979674835200619856401 : Int) * 2420704000156160654452994936925838014374793037339756076089392519409128778687556174257711353170241 * 1247341643807605271803089 := rfl
  have hBridge15 : (q11EdgeS000G012082P01LogP4 * (q11EdgeS000G012082P01LogY ^ 2)) = N3.frac (2447406437300563013827142341548881139722821946221258208180626060895875127387611371979674835200619856401) (3019444906726430999298294893336215394623732532382422644784500870499909913260056058259028634869654669291243344846446674449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3019444906726430999298294893336215394623732532382422644784500870499909913260056058259028634869654669291243344846446674449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3019444906726430999298294893336215394623732532382422644784500870499909913260056058259028634869654669291243344846446674449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2447406437300563013827142341548881139722821946221258208180626060895875127387611371979674835200619856401 : Int) * 3019444906726430999298294893336215394623732532382422644784500870499909913260056058259028634869654669291243344846446674449 = (2447406437300563013827142341548881139722821946221258208180626060895875127387611371979674835200619856401 : Int) * 3019444906726430999298294893336215394623732532382422644784500870499909913260056058259028634869654669291243344846446674449 := rfl
  have hBridge19 : (q11EdgeS000G012082P01LogP4 * (q11EdgeS000G012082P01LogY ^ 2)) = q11EdgeS000G012082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P01LogY ^ 2) 4 q11EdgeS000G012082P01LogP4 q11EdgeS000G012082P01LogP5 q11EdgeS000G012082P01LogP4_exact hBridge19
theorem q11EdgeS000G012082P01LogP6_exact : (q11EdgeS000G012082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P01LogP6 := by
  have hBridge1 : q11EdgeS000G012082P01LogP6 = N3.frac (735270797534367213208341718720539574020714519015723967073453012681672023758050722006265662385617232859826738389125064614881) (3766279373342647818782119020101627663698038579218401105965106148120478844054941480543796715737941914668213675491788435767198126181821434015572961) := rfl
  have hBridge2 : q11EdgeS000G012082P01LogP5 = N3.frac (2447406437300563013827142341548881139722821946221258208180626060895875127387611371979674835200619856401) (3019444906726430999298294893336215394623732532382422644784500870499909913260056058259028634869654669291243344846446674449) := rfl
  have hBridge3 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hInt4 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge8 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge10 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge9.trans hBridge8
  have hInt11 : (3019444906726430999298294893336215394623732532382422644784500870499909913260056058259028634869654669291243344846446674449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3766279373342647818782119020101627663698038579218401105965106148120478844054941480543796715737941914668213675491788435767198126181821434015572961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2447406437300563013827142341548881139722821946221258208180626060895875127387611371979674835200619856401 : Int) * (300428562386783286481 : Int) * (3766279373342647818782119020101627663698038579218401105965106148120478844054941480543796715737941914668213675491788435767198126181821434015572961 : Int) = (735270797534367213208341718720539574020714519015723967073453012681672023758050722006265662385617232859826738389125064614881 : Int) * 3019444906726430999298294893336215394623732532382422644784500870499909913260056058259028634869654669291243344846446674449 * 1247341643807605271803089 := rfl
  have hBridge15 : (q11EdgeS000G012082P01LogP5 * (q11EdgeS000G012082P01LogY ^ 2)) = N3.frac (735270797534367213208341718720539574020714519015723967073453012681672023758050722006265662385617232859826738389125064614881) (3766279373342647818782119020101627663698038579218401105965106148120478844054941480543796715737941914668213675491788435767198126181821434015572961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3766279373342647818782119020101627663698038579218401105965106148120478844054941480543796715737941914668213675491788435767198126181821434015572961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3766279373342647818782119020101627663698038579218401105965106148120478844054941480543796715737941914668213675491788435767198126181821434015572961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (735270797534367213208341718720539574020714519015723967073453012681672023758050722006265662385617232859826738389125064614881 : Int) * 3766279373342647818782119020101627663698038579218401105965106148120478844054941480543796715737941914668213675491788435767198126181821434015572961 = (735270797534367213208341718720539574020714519015723967073453012681672023758050722006265662385617232859826738389125064614881 : Int) * 3766279373342647818782119020101627663698038579218401105965106148120478844054941480543796715737941914668213675491788435767198126181821434015572961 := rfl
  have hBridge19 : (q11EdgeS000G012082P01LogP5 * (q11EdgeS000G012082P01LogY ^ 2)) = q11EdgeS000G012082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P01LogY ^ 2) 5 q11EdgeS000G012082P01LogP5 q11EdgeS000G012082P01LogP6 q11EdgeS000G012082P01LogP5_exact hBridge19
def q11EdgeS000G012082P01LogPositive : QI := ⟨((1558377264969 : Rat) / 1099511627776), ((1558377264971 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P01LogPositive_exact : logPos q11EdgeS000G012082P01LogArgument q11EdgeS000G012082P01LogK = q11EdgeS000G012082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082P01LogArgument q11EdgeS000G012082P01LogK q11EdgeS000G012082P01LogDown q11EdgeS000G012082P01LogUp q11EdgeS000G012082P01LogY q11EdgeS000G012082P01LogH0 q11EdgeS000G012082P01LogP6 q11EdgeS000G012082P01LogPositive
    q11EdgeS000G012082P01LogDown_exact q11EdgeS000G012082P01LogUp_exact q11EdgeS000G012082P01LogY_exact q11EdgeS000G012082P01LogH0_exact q11EdgeS000G012082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P01LogDown = N3.frac (567088689079) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G012082P01LogUp = N3.frac (1134177378159) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082P01LogY = N3.frac (17332875191) (1116844502967) := rfl
  have hBridge7 : q11EdgeS000G012082P01LogH0 = N3.frac (1162579632819350901162656611905290755644533992939797526791320376555146556566392183112503596198036492132508897249013481454028) (1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865) := rfl
  have hBridge8 : q11EdgeS000G012082P01LogP6 = N3.frac (735270797534367213208341718720539574020714519015723967073453012681672023758050722006265662385617232859826738389125064614881) (3766279373342647818782119020101627663698038579218401105965106148120478844054941480543796715737941914668213675491788435767198126181821434015572961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (567088689079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567088689078 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116844502967 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116844502966 rfl
  have hInt15 : (0 : Int) * 1116844502967 ≤ (17332875191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17332875191 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G012082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17332875191 : Int) * (1162579632819350901162656611905290755644533992939797526791320376555146556566392183112503596198036492132508897249013481454028 : Int) * (1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455 : Int) = (20150847675256416619485703844145329380152786460982385708684434788925477793678697215047042744439228637396230149714193921919060528219348 : Int) * 1116844502967 * 1162486289089675934729843533934442926930137024967232718242032835142465316605121582429726024424817047677128687765881969662865 := rfl
  have hBridge21 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogH0) = N3.frac (20150847675256416619485703844145329380152786460982385708684434788925477793678697215047042744439228637396230149714193921919060528219348) (1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (20150847675256416619485703844145329380152786460982385708684434788925477793678697215047042744439228637396230149714193921919060528219348 : Int) * (1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455 : Int) = (40301695350512833238971407688290658760305572921964771417368869577850955587357394430094085488878457274792460299428387843838121056438696 : Int) * 1 * 1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogH0)) = N3.frac (40301695350512833238971407688290658760305572921964771417368869577850955587357394430094085488878457274792460299428387843838121056438696) (1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3766279373342647818782119020101627663698038579218401105965106148120478844054941480543796715737941914668213675491788435767198126181821434015572961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4206348414755733732551442404272439429890533326179966038532042074843012075822579820678207743863428724311137429118378684834334796557750108943869770565769475287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17332875191 : Int) * (735270797534367213208341718720539574020714519015723967073453012681672023758050722006265662385617232859826738389125064614881 : Int) * (4206348414755733732551442404272439429890533326179966038532042074843012075822579820678207743863428724311137429118378684834334796557750108943869770565769475287 : Int) = (12744356965250217439702673690661540644677350806741139687791554598214361400994679945982039846118846810658160854383313136659542854317271 : Int) * 1116844502967 * 3766279373342647818782119020101627663698038579218401105965106148120478844054941480543796715737941914668213675491788435767198126181821434015572961 := rfl
  have hBridge31 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogP6) = N3.frac (12744356965250217439702673690661540644677350806741139687791554598214361400994679945982039846118846810658160854383313136659542854317271) (4206348414755733732551442404272439429890533326179966038532042074843012075822579820678207743863428724311137429118378684834334796557750108943869770565769475287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116844502967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17332875191 : Int) * (17332875191 : Int) * (1247341643807605271803089 : Int) = (300428562386783286481 : Int) * 1116844502967 * 1116844502967 := rfl
  have hBridge36 : (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) = N3.frac (300428562386783286481) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G012082P01LogY ^ 2) = (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogY) := pow_two q11EdgeS000G012082P01LogY
  have hBridge38 : (q11EdgeS000G012082P01LogY ^ 2) = N3.frac (300428562386783286481) (1247341643807605271803089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1247341643807605271803089 - (300428562386783286481 : Int) * 1) * (1247341643807605271803089 : Int) = (1247041215245218488516608 : Int) * 1 * 1247341643807605271803089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G012082P01LogY ^ 2)) = N3.frac (1247041215245218488516608) (1247341643807605271803089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4206348414755733732551442404272439429890533326179966038532042074843012075822579820678207743863428724311137429118378684834334796557750108943869770565769475287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1247341643807605271803089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4205335294402206989444069468904253817686748719841009546826899580412377656818451148583581181369773319863733687187346850340538589358055845810254600701701259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1247041215245218488516608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12744356965250217439702673690661540644677350806741139687791554598214361400994679945982039846118846810658160854383313136659542854317271 : Int) * 1247341643807605271803089 * (4205335294402206989444069468904253817686748719841009546826899580412377656818451148583581181369773319863733687187346850340538589358055845810254600701701259264 : Int) = (12744356965250217439702673690661540644677350806741139687791554598214361400994679945982039846118846810658160854383313136659542854317271 : Int) * 4206348414755733732551442404272439429890533326179966038532042074843012075822579820678207743863428724311137429118378684834334796557750108943869770565769475287 * (1247041215245218488516608 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogP6) / ((1 : Rat) - (q11EdgeS000G012082P01LogY ^ 2))) = N3.frac (12744356965250217439702673690661540644677350806741139687791554598214361400994679945982039846118846810658160854383313136659542854317271) (4205335294402206989444069468904253817686748719841009546826899580412377656818451148583581181369773319863733687187346850340538589358055845810254600701701259264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4205335294402206989444069468904253817686748719841009546826899580412377656818451148583581181369773319863733687187346850340538589358055845810254600701701259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2102667647201103494722034734452126908843374359920504773413449790206188828409225574291790590684886659931866843593673425170269294679027922905127300350850629632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12744356965250217439702673690661540644677350806741139687791554598214361400994679945982039846118846810658160854383313136659542854317271 : Int) * (2102667647201103494722034734452126908843374359920504773413449790206188828409225574291790590684886659931866843593673425170269294679027922905127300350850629632 : Int) = (12744356965250217439702673690661540644677350806741139687791554598214361400994679945982039846118846810658160854383313136659542854317271 : Int) * 1 * 4205335294402206989444069468904253817686748719841009546826899580412377656818451148583581181369773319863733687187346850340538589358055845810254600701701259264 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogP6) / ((1 : Rat) - (q11EdgeS000G012082P01LogY ^ 2)))) = N3.frac (12744356965250217439702673690661540644677350806741139687791554598214361400994679945982039846118846810658160854383313136659542854317271) (2102667647201103494722034734452126908843374359920504773413449790206188828409225574291790590684886659931866843593673425170269294679027922905127300350850629632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G012082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G012082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G012082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G012082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1134177378159 : Int) * 549755813888 - (567088689079 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G012082P01LogUp - q11EdgeS000G012082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134177378158 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (567088689079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1134177378158 : Int) = (1 : Int) * 1099511627776 * (567088689079 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G012082P01LogUp - q11EdgeS000G012082P01LogDown) / q11EdgeS000G012082P01LogDown) = N3.frac (1) (1134177378158) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2102667647201103494722034734452126908843374359920504773413449790206188828409225574291790590684886659931866843593673425170269294679027922905127300350850629632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (24531122550679540771757071901941480603172700865739222356490247552405536331440965033404223557990344365871779841926189960319808437921992433893151837426590679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((40301695350512833238971407688290658760305572921964771417368869577850955587357394430094085488878457274792460299428387843838121056438696 : Int) * 2102667647201103494722034734452126908843374359920504773413449790206188828409225574291790590684886659931866843593673425170269294679027922905127300350850629632 - (12744356965250217439702673690661540644677350806741139687791554598214361400994679945982039846118846810658160854383313136659542854317271 : Int) * 1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455) * (24531122550679540771757071901941480603172700865739222356490247552405536331440965033404223557990344365871779841926189960319808437921992433893151837426590679040 : Int) = (761482956762819625059379419122689798918879333301436166666036822935178633871871377055446886604953281921089906346858465976799300354411888351375695341492508553 : Int) * 1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455 * 2102667647201103494722034734452126908843374359920504773413449790206188828409225574291790590684886659931866843593673425170269294679027922905127300350850629632 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogP6) / ((1 : Rat) - (q11EdgeS000G012082P01LogY ^ 2))))) = N3.frac (761482956762819625059379419122689798918879333301436166666036822935178633871871377055446886604953281921089906346858465976799300354411888351375695341492508553) (24531122550679540771757071901941480603172700865739222356490247552405536331440965033404223557990344365871779841926189960319808437921992433893151837426590679040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G012082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (24531122550679540771757071901941480603172700865739222356490247552405536331440965033404223557990344365871779841926189960319808437921992433893151837426590679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2339470152919725491691310110277317104642171942304537044190430407753518708366486075725958209799799381816080078308695789367657512466620677365603622191104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((761482956762819625059379419122689798918879333301436166666036822935178633871871377055446886604953281921089906346858465976799300354411888351375695341492508553 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 24531122550679540771757071901941480603172700865739222356490247552405536331440965033404223557990344365871779841926189960319808437921992433893151837426590679040) * (2339470152919725491691310110277317104642171942304537044190430407753518708366486075725958209799799381816080078308695789367657512466620677365603622191104000000000000000000000 : Int) = (3315814954825482862311311619663677083103911469286357966095184485770661274974142246567347151510554505616569788137792585499620543226286725570003500938461277769576169204418361 : Int) * 24531122550679540771757071901941480603172700865739222356490247552405536331440965033404223557990344365871779841926189960319808437921992433893151837426590679040 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogP6) / ((1 : Rat) - (q11EdgeS000G012082P01LogY ^ 2))))) + ((q11EdgeS000G012082P01LogK : Rat) * L2.lo)) = N3.frac (3315814954825482862311311619663677083103911469286357966095184485770661274974142246567347151510554505616569788137792585499620543226286725570003500938461277769576169204418361) (2339470152919725491691310110277317104642171942304537044190430407753518708366486075725958209799799381816080078308695789367657512466620677365603622191104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2102667647201103494722034734452126908843374359920504773413449790206188828409225574291790590684886659931866843593673425170269294679027922905127300350850629632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (73593367652038622315271215705824441809518102597217667069470742657216608994322895100212670673971033097615339525778569880959425313765977301679455512279772037120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((40301695350512833238971407688290658760305572921964771417368869577850955587357394430094085488878457274792460299428387843838121056438696 : Int) * 2102667647201103494722034734452126908843374359920504773413449790206188828409225574291790590684886659931866843593673425170269294679027922905127300350850629632 + (12744356965250217439702673690661540644677350806741139687791554598214361400994679945982039846118846810658160854383313136659542854317271 : Int) * 1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455) * (73593367652038622315271215705824441809518102597217667069470742657216608994322895100212670673971033097615339525778569880959425313765977301679455512279772037120 : Int) = (2284448870288458875179030362355636911977417187062654807843237883362007781393759539988215665112929473359488461829803717207143972323042496973693254024279734629 : Int) * 1298316421744311394214453235078691708689317584782733094666443515772380527158883305535331881954719697672871131181583382068509433482220455 * 2102667647201103494722034734452126908843374359920504773413449790206188828409225574291790590684886659931866843593673425170269294679027922905127300350850629632 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogP6) / ((1 : Rat) - (q11EdgeS000G012082P01LogY ^ 2))))) = N3.frac (2284448870288458875179030362355636911977417187062654807843237883362007781393759539988215665112929473359488461829803717207143972323042496973693254024279734629) (73593367652038622315271215705824441809518102597217667069470742657216608994322895100212670673971033097615339525778569880959425313765977301679455512279772037120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (73593367652038622315271215705824441809518102597217667069470742657216608994322895100212670673971033097615339525778569880959425313765977301679455512279772037120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134177378158 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (73593367652038622315271215705824441809518102597217667069470742657216608994322895100212670673971033097615339525778569880959425313765977301679455512279772037120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2284448870288458875179030362355636911977417187062654807843237883362007781393759539988215665112929473359488461829803717207143972323042496973693254024279734629 : Int) * 1134177378158 + (1 : Int) * 73593367652038622315271215705824441809518102597217667069470742657216608994322895100212670673971033097615339525778569880959425313765977301679455512279772037120) * (73593367652038622315271215705824441809518102597217667069470742657216608994322895100212670673971033097615339525778569880959425313765977301679455512279772037120 : Int) = (2284448870353345875280866705188407707674108164520539643348105326644500836566107287411804245106001487387144067989535950689004934807188775935422699862094887269 : Int) * 73593367652038622315271215705824441809518102597217667069470742657216608994322895100212670673971033097615339525778569880959425313765977301679455512279772037120 * 1134177378158 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogP6) / ((1 : Rat) - (q11EdgeS000G012082P01LogY ^ 2))))) + ((q11EdgeS000G012082P01LogUp - q11EdgeS000G012082P01LogDown) / q11EdgeS000G012082P01LogDown)) = N3.frac (2284448870353345875280866705188407707674108164520539643348105326644500836566107287411804245106001487387144067989535950689004934807188775935422699862094887269) (73593367652038622315271215705824441809518102597217667069470742657216608994322895100212670673971033097615339525778569880959425313765977301679455512279772037120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G012082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (73593367652038622315271215705824441809518102597217667069470742657216608994322895100212670673971033097615339525778569880959425313765977301679455512279772037120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7018410458759176475073930330831951313926515826913611132571291223260556125099458227177874629399398145448240234926087368102972537399862032096810866573312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2284448870353345875280866705188407707674108164520539643348105326644500836566107287411804245106001487387144067989535950689004934807188775935422699862094887269 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 73593367652038622315271215705824441809518102597217667069470742657216608994322895100212670673971033097615339525778569880959425313765977301679455512279772037120) * (7018410458759176475073930330831951313926515826913611132571291223260556125099458227177874629399398145448240234926087368102972537399862032096810866573312000000000000000000000 : Int) = (9947444864482636693494633862508603228409864881570839190164161308629713800535966878095433712534878108049994292763530975622114280206386102407643718191775178925389475537807957 : Int) * 73593367652038622315271215705824441809518102597217667069470742657216608994322895100212670673971033097615339525778569880959425313765977301679455512279772037120 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogP6) / ((1 : Rat) - (q11EdgeS000G012082P01LogY ^ 2))))) + ((q11EdgeS000G012082P01LogUp - q11EdgeS000G012082P01LogDown) / q11EdgeS000G012082P01LogDown)) + ((q11EdgeS000G012082P01LogK : Rat) * L2.hi)) = N3.frac (9947444864482636693494633862508603228409864881570839190164161308629713800535966878095433712534878108049994292763530975622114280206386102407643718191775178925389475537807957) (7018410458759176475073930330831951313926515826913611132571291223260556125099458227177874629399398145448240234926087368102972537399862032096810866573312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2339470152919725491691310110277317104642171942304537044190430407753518708366486075725958209799799381816080078308695789367657512466620677365603622191104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558377264969 : Int) * 2339470152919725491691310110277317104642171942304537044190430407753518708366486075725958209799799381816080078308695789367657512466620677365603622191104000000000000000000000 ≤ (3315814954825482862311311619663677083103911469286357966095184485770661274974142246567347151510554505616569788137792585499620543226286725570003500938461277769576169204418361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 520566392929336915609391653819441283264370566714482866861352040608565441592838822843828035405757653495093941934813449025536244584013928934056562535800451568434994411995136 rfl
  have hInt114 : (3315814954825482862311311619663677083103911469286357966095184485770661274974142246567347151510554505616569788137792585499620543226286725570003500938461277769576169204418361 : Int) * 1099511627776 < ((1558377264969 : Int)+1) * 2339470152919725491691310110277317104642171942304537044190430407753518708366486075725958209799799381816080078308695789367657512466620677365603622191104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1818903759990388576081918456457875821377801375590054177329078367144953266773647252882130174394041728320986136373882340342121267882606748431547059655303548431565005588004863 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogP6) / ((1 : Rat) - (q11EdgeS000G012082P01LogY ^ 2))))) + ((q11EdgeS000G012082P01LogK : Rat) * L2.lo))) = N3.frac (1558377264969) 1099511627776 := root129_rdn_cert (1558377264969 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7018410458759176475073930330831951313926515826913611132571291223260556125099458227177874629399398145448240234926087368102972537399862032096810866573312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558377264971 : Int)-1) * 7018410458759176475073930330831951313926515826913611132571291223260556125099458227177874629399398145448240234926087368102972537399862032096810866573312000000000000000000000 < (9947444864482636693494633862508603228409864881570839190164161308629713800535966878095433712534878108049994292763530975622114280206386102407643718191775178925389475537807957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1347183837434340577740961188057658125119628589137709063143836954637442070510093280944248088077562020313537648092286332200131854198104783806199760807992703354159831955013631 rfl
  have hInt118 : (9947444864482636693494633862508603228409864881570839190164161308629713800535966878095433712534878108049994292763530975622114280206386102407643718191775178925389475537807957 : Int) * 1099511627776 ≤ (1558377264971 : Int) * 7018410458759176475073930330831951313926515826913611132571291223260556125099458227177874629399398145448240234926087368102972537399862032096810866573312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5671226621324835897332969142774293188806887237775902069427454268623114054589364946233626541321836125134702586833801035902840683201757248290611105765319296645840168044986368 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogP6) / ((1 : Rat) - (q11EdgeS000G012082P01LogY ^ 2))))) + ((q11EdgeS000G012082P01LogUp - q11EdgeS000G012082P01LogDown) / q11EdgeS000G012082P01LogDown)) + ((q11EdgeS000G012082P01LogK : Rat) * L2.hi))) = N3.frac (1558377264971) 1099511627776 := root129_rup_cert (1558377264971 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G012082P01LogPositive.lo = N3.frac (1558377264969) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G012082P01LogPositive.hi = N3.frac (1558377264971) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558377264969 : Int) * 1099511627776 = (1558377264969 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogP6) / ((1 : Rat) - (q11EdgeS000G012082P01LogY ^ 2))))) + ((q11EdgeS000G012082P01LogK : Rat) * L2.lo))) = q11EdgeS000G012082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558377264971 : Int) * 1099511627776 = (1558377264971 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P01LogY * q11EdgeS000G012082P01LogP6) / ((1 : Rat) - (q11EdgeS000G012082P01LogY ^ 2))))) + ((q11EdgeS000G012082P01LogUp - q11EdgeS000G012082P01LogDown) / q11EdgeS000G012082P01LogDown)) + ((q11EdgeS000G012082P01LogK : Rat) * L2.hi))) = q11EdgeS000G012082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G012082P01LogValue : QI := ⟨((1558377264969 : Rat) / 1099511627776), ((1558377264971 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P01LogValue_exact : logI q11EdgeS000G012082P01LogArgument = q11EdgeS000G012082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082P01LogArgument q11EdgeS000G012082P01LogK q11EdgeS000G012082P01LogPositive q11EdgeS000G012082P01LogValue q11EdgeS000G012082P01LogK_exact q11EdgeS000G012082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P01LogArgument = N3.frac (1612059325614598070622341790010375179331409) (390696818529448854583243992533998506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390696818529448854583243992533998506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390696818529448854583243992533998506249999 rfl
  have hInt7 : (0 : Int) * 390696818529448854583243992533998506250000 < (1612059325614598070622341790010375179331409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612059325614598070622341790010375179331408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P01LogPositive.lo = N3.frac (1558377264969) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G012082P01LogPositive.hi = N3.frac (1558377264971) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G012082P01LogValue.lo = N3.frac (1558377264969) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G012082P01LogValue.hi = N3.frac (1558377264971) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1558377264969 : Int) * 1099511627776 = (1558377264969 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G012082P01LogPositive.lo = q11EdgeS000G012082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1558377264971 : Int) * 1099511627776 = (1558377264971 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G012082P01LogPositive.hi = q11EdgeS000G012082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082P01AtanMagnitude : Rat := ((1269594826113511286903 : Rat) / 13722358412500000000)
def q11EdgeS000G012082P01AtanReduced : Rat := ((13722358412500000000 : Rat) / 1269594826113511286903)
def q11EdgeS000G012082P01AtanRatio : Rat := ((13722358412500000000 : Rat) / 1269594826113511286903)
def q11EdgeS000G012082P01AtanDown : Rat := ((5942010917 : Rat) / 549755813888)
def q11EdgeS000G012082P01AtanUp : Rat := ((11884021835 : Rat) / 1099511627776)
def q11EdgeS000G012082P01AtanIndex : Nat := 0
theorem q11EdgeS000G012082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082P01AtanArgument = q11EdgeS000G012082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082P01AtanArgument = N3.frac (1269594826113511286903) (13722358412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13722358412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13722358412499999999 rfl
  have hInt5 : (0 : Int) * 13722358412500000000 ≤ (1269594826113511286903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269594826113511286903 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082P01AtanMagnitude = N3.frac (1269594826113511286903) (13722358412500000000) := rfl
  have hInt8 : (13722358412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13722358412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269594826113511286903 : Int) * 13722358412500000000 = (1269594826113511286903 : Int) * 13722358412500000000 := rfl
  have hBridge11 : q11EdgeS000G012082P01AtanArgument = q11EdgeS000G012082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082P01AtanMagnitude = q11EdgeS000G012082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G012082P01AtanMagnitude = N3.frac (1269594826113511286903) (13722358412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13722358412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13722358412499999999 rfl
  have hInt5 : (1 : Int) * 13722358412500000000 < (1269594826113511286903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255872467701011286902 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13722358412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1269594826113511286903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269594826113511286903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13722358412500000000 * (1269594826113511286903 : Int) = (13722358412500000000 : Int) * 1 * (1269594826113511286903 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082P01AtanMagnitude) = N3.frac (13722358412500000000) (1269594826113511286903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082P01AtanReduced = N3.frac (13722358412500000000) (1269594826113511286903) := rfl
  have hInt14 : (1269594826113511286903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269594826113511286903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13722358412500000000 : Int) * 1269594826113511286903 = (13722358412500000000 : Int) * 1269594826113511286903 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082P01AtanMagnitude) = q11EdgeS000G012082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082P01AtanIndex_exact : atIdx q11EdgeS000G012082P01AtanReduced = q11EdgeS000G012082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G012082P01AtanReduced = N3.frac (13722358412500000000) (1269594826113511286903) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1269594826113511286903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269594826113511286902 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13722358412500000000 : Int) * 8 < (1 : Int) * 1269594826113511286903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159815958813511286902 rfl
  have hBridge13 : q11EdgeS000G012082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082P01AtanIndex]
theorem q11EdgeS000G012082P01AtanRatio_exact : (q11EdgeS000G012082P01AtanReduced - (q11EdgeS000G012082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082P01AtanReduced * ((q11EdgeS000G012082P01AtanIndex : Rat) / 4)) = q11EdgeS000G012082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G012082P01AtanReduced = N3.frac (13722358412500000000) (1269594826113511286903) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1269594826113511286903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269594826113511286903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13722358412500000000 : Int) * 1 - (0 : Int) * 1269594826113511286903) * (1269594826113511286903 : Int) = (13722358412500000000 : Int) * 1269594826113511286903 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082P01AtanReduced - ((q11EdgeS000G012082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (13722358412500000000) (1269594826113511286903) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1269594826113511286903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13722358412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1269594826113511286903 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082P01AtanReduced * ((q11EdgeS000G012082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082P01AtanReduced * ((q11EdgeS000G012082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1269594826113511286903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1269594826113511286903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13722358412500000000 : Int) * 1 * (1269594826113511286903 : Int) = (13722358412500000000 : Int) * 1269594826113511286903 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P01AtanReduced - ((q11EdgeS000G012082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P01AtanReduced * ((q11EdgeS000G012082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13722358412500000000) (1269594826113511286903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082P01AtanRatio = N3.frac (13722358412500000000) (1269594826113511286903) := rfl
  have hInt35 : (1269594826113511286903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1269594826113511286903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13722358412500000000 : Int) * 1269594826113511286903 = (13722358412500000000 : Int) * 1269594826113511286903 := rfl
  have hBridge38 : ((q11EdgeS000G012082P01AtanReduced - ((q11EdgeS000G012082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P01AtanReduced * ((q11EdgeS000G012082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082P01AtanDown_exact : rdn q11EdgeS000G012082P01AtanRatio = q11EdgeS000G012082P01AtanDown := by
  have hBridge1 : q11EdgeS000G012082P01AtanRatio = N3.frac (13722358412500000000) (1269594826113511286903) := rfl
  have hInt2 : 0 < (1269594826113511286903 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11884021834 : Int) * 1269594826113511286903 ≤ (13722358412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1187160769639309759898 rfl
  have hInt4 : (13722358412500000000 : Int) * 1099511627776 < ((11884021834 : Int)+1) * 1269594826113511286903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82434056474201527004 rfl
  have hBridge5 : (rdn q11EdgeS000G012082P01AtanRatio) = N3.frac (11884021834) 1099511627776 := root129_rdn_cert (11884021834 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11884021834 : Int) * 549755813888 = (5942010917 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082P01AtanRatio) = q11EdgeS000G012082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082P01AtanUp_exact : rup q11EdgeS000G012082P01AtanRatio = q11EdgeS000G012082P01AtanUp := by
  have hBridge1 : q11EdgeS000G012082P01AtanRatio = N3.frac (13722358412500000000) (1269594826113511286903) := rfl
  have hInt2 : 0 < (1269594826113511286903 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11884021835 : Int)-1) * 1269594826113511286903 < (13722358412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187160769639309759897 rfl
  have hInt4 : (13722358412500000000 : Int) * 1099511627776 ≤ (11884021835 : Int) * 1269594826113511286903 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82434056474201527005 rfl
  have hBridge5 : (rup q11EdgeS000G012082P01AtanRatio) = N3.frac (11884021835) 1099511627776 := root129_rup_cert (11884021835 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P01AtanUp = N3.frac (11884021835) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11884021835 : Int) * 1099511627776 = (11884021835 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082P01AtanRatio) = q11EdgeS000G012082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082P01AtanH0 : Rat := ((8737448660604954239640122089701892479810982409817037295519623999012117632476070492987168995255781042093973553773769386717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G012082P01AtanH1 : Rat := ((9636297325791986663187758925898887860005229836084741565239895632062386689542687691691231839328987 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G012082P01AtanH2 : Rat := ((19130044582710422309788804138140095872950398589828626434438344224290341037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G012082P01AtanH3 : Rat := ((9042219789811461186317895845390807291463676613455 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G012082P01AtanH4 : Rat := ((3324228236496590505813983 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G012082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P01AtanP1 : Rat := ((35307493737747180889 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G012082P01AtanP2 : Rat := ((1246619114041056394287105463666886830321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G012082P01AtanP3 : Rat := ((44014996562360537380029367637459661797425870901318636935369 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G012082P01AtanP4 : Rat := ((1554059215492508367742137776993805569260217039373518318768564331701590244963041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G012082P01AtanP5 : Rat := ((54869936019090035910665957367249402251425548233674180483387908114510769409587350985919429746523449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G012082P01AtanP6 : Rat := ((1937319922384609922929060195246040593516898751441181282562375252204544696664907053177300522994802479091519348283166161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G012082P01AtanH6_exact : hsum (-q11EdgeS000G012082P01AtanDown ^ 2) 6 0 = q11EdgeS000G012082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5942010917 : Int) * (5942010917 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01AtanDown ^ 2) = (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) := pow_two q11EdgeS000G012082P01AtanDown
  have hBridge8 : (q11EdgeS000G012082P01AtanDown ^ 2) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P01AtanDown ^ 2)) = N3.frac (-35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082P01AtanH5_exact : hsum (-q11EdgeS000G012082P01AtanDown ^ 2) 5 1 = q11EdgeS000G012082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5942010917 : Int) * (5942010917 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01AtanDown ^ 2) = (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) := pow_two q11EdgeS000G012082P01AtanDown
  have hBridge8 : (q11EdgeS000G012082P01AtanDown ^ 2) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P01AtanDown ^ 2)) = N3.frac (-35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-35307493737747180889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH6)) = q11EdgeS000G012082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P01AtanDown ^ 2) 5 0 q11EdgeS000G012082P01AtanH6 q11EdgeS000G012082P01AtanH5 q11EdgeS000G012082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c0d4c37613841769 : q11EdgeS000G012082P01AtanH4 = N3.frac (3324228236496590505813983) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanH4_exact : hsum (-q11EdgeS000G012082P01AtanDown ^ 2) 4 2 = q11EdgeS000G012082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5942010917 : Int) * (5942010917 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01AtanDown ^ 2) = (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) := pow_two q11EdgeS000G012082P01AtanDown
  have hBridge8 : (q11EdgeS000G012082P01AtanDown ^ 2) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P01AtanDown ^ 2)) = N3.frac (-35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P01AtanH4 = N3.frac (3324228236496590505813983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c0d4c37613841769
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-35307493737747180889 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-35307493737747180889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH5) = N3.frac (-35307493737747180889) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-35307493737747180889 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324228236496590505813983 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH5)) = N3.frac (3324228236496590505813983) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324228236496590505813983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324228236496590505813983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH5)) = q11EdgeS000G012082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P01AtanDown ^ 2) 4 1 q11EdgeS000G012082P01AtanH5 q11EdgeS000G012082P01AtanH4 q11EdgeS000G012082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_922e9e9d8212d793 : q11EdgeS000G012082P01AtanH3 = N3.frac (9042219789811461186317895845390807291463676613455) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanH3_exact : hsum (-q11EdgeS000G012082P01AtanDown ^ 2) 3 3 = q11EdgeS000G012082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5942010917 : Int) * (5942010917 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01AtanDown ^ 2) = (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) := pow_two q11EdgeS000G012082P01AtanDown
  have hBridge8 : (q11EdgeS000G012082P01AtanDown ^ 2) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P01AtanDown ^ 2)) = N3.frac (-35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P01AtanH3 = N3.frac (9042219789811461186317895845390807291463676613455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_922e9e9d8212d793
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P01AtanH4 = N3.frac (3324228236496590505813983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c0d4c37613841769
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-35307493737747180889 : Int) * (3324228236496590505813983 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-117370167642945723914865291599127522486570887 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH4) = N3.frac (-117370167642945723914865291599127522486570887) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-117370167642945723914865291599127522486570887 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042219789811461186317895845390807291463676613455 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH4)) = N3.frac (9042219789811461186317895845390807291463676613455) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042219789811461186317895845390807291463676613455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042219789811461186317895845390807291463676613455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH4)) = q11EdgeS000G012082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P01AtanDown ^ 2) 3 2 q11EdgeS000G012082P01AtanH4 q11EdgeS000G012082P01AtanH3 q11EdgeS000G012082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_35315d003a5615a2 : q11EdgeS000G012082P01AtanH2 = N3.frac (19130044582710422309788804138140095872950398589828626434438344224290341037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanH2_exact : hsum (-q11EdgeS000G012082P01AtanDown ^ 2) 2 4 = q11EdgeS000G012082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5942010917 : Int) * (5942010917 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01AtanDown ^ 2) = (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) := pow_two q11EdgeS000G012082P01AtanDown
  have hBridge8 : (q11EdgeS000G012082P01AtanDown ^ 2) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P01AtanDown ^ 2)) = N3.frac (-35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P01AtanH2 = N3.frac (19130044582710422309788804138140095872950398589828626434438344224290341037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_35315d003a5615a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P01AtanH3 = N3.frac (9042219789811461186317895845390807291463676613455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_922e9e9d8212d793
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-35307493737747180889 : Int) * (9042219789811461186317895845390807291463676613455 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-319258118604101796067822418363736248815096205537019294434584816261495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH3) = N3.frac (-319258118604101796067822418363736248815096205537019294434584816261495) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-319258118604101796067822418363736248815096205537019294434584816261495 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130044582710422309788804138140095872950398589828626434438344224290341037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH3)) = N3.frac (19130044582710422309788804138140095872950398589828626434438344224290341037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130044582710422309788804138140095872950398589828626434438344224290341037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130044582710422309788804138140095872950398589828626434438344224290341037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH3)) = q11EdgeS000G012082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P01AtanDown ^ 2) 2 3 q11EdgeS000G012082P01AtanH3 q11EdgeS000G012082P01AtanH2 q11EdgeS000G012082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d2b61205e6b4ccbc : q11EdgeS000G012082P01AtanH1 = N3.frac (9636297325791986663187758925898887860005229836084741565239895632062386689542687691691231839328987) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanH1_exact : hsum (-q11EdgeS000G012082P01AtanDown ^ 2) 1 5 = q11EdgeS000G012082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5942010917 : Int) * (5942010917 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01AtanDown ^ 2) = (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) := pow_two q11EdgeS000G012082P01AtanDown
  have hBridge8 : (q11EdgeS000G012082P01AtanDown ^ 2) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P01AtanDown ^ 2)) = N3.frac (-35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P01AtanH1 = N3.frac (9636297325791986663187758925898887860005229836084741565239895632062386689542687691691231839328987) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d2b61205e6b4ccbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P01AtanH2 = N3.frac (19130044582710422309788804138140095872950398589828626434438344224290341037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_35315d003a5615a2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-35307493737747180889 : Int) * (19130044582710422309788804138140095872950398589828626434438344224290341037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-675433929306872617905412483271094549940958141562924169608496979268713881686664857679138841893 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH2) = N3.frac (-675433929306872617905412483271094549940958141562924169608496979268713881686664857679138841893) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-675433929306872617905412483271094549940958141562924169608496979268713881686664857679138841893 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636297325791986663187758925898887860005229836084741565239895632062386689542687691691231839328987 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH2)) = N3.frac (9636297325791986663187758925898887860005229836084741565239895632062386689542687691691231839328987) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636297325791986663187758925898887860005229836084741565239895632062386689542687691691231839328987 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636297325791986663187758925898887860005229836084741565239895632062386689542687691691231839328987 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH2)) = q11EdgeS000G012082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P01AtanDown ^ 2) 1 4 q11EdgeS000G012082P01AtanH2 q11EdgeS000G012082P01AtanH1 q11EdgeS000G012082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2b4387a167988cbd : q11EdgeS000G012082P01AtanH0 = N3.frac (8737448660604954239640122089701892479810982409817037295519623999012117632476070492987168995255781042093973553773769386717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanH0_exact : hsum (-q11EdgeS000G012082P01AtanDown ^ 2) 0 6 = q11EdgeS000G012082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5942010917 : Int) * (5942010917 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P01AtanDown ^ 2) = (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) := pow_two q11EdgeS000G012082P01AtanDown
  have hBridge8 : (q11EdgeS000G012082P01AtanDown ^ 2) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P01AtanDown ^ 2)) = N3.frac (-35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P01AtanH0 = N3.frac (8737448660604954239640122089701892479810982409817037295519623999012117632476070492987168995255781042093973553773769386717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2b4387a167988cbd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P01AtanH1 = N3.frac (9636297325791986663187758925898887860005229836084741565239895632062386689542687691691231839328987) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d2b61205e6b4ccbc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-35307493737747180889 : Int) * (9636297325791986663187758925898887860005229836084741565239895632062386689542687691691231839328987 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-340233507485470474877842905955317603500570801380157564589546313413627571150932200058689427497850411304269356670129443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH1) = N3.frac (-340233507485470474877842905955317603500570801380157564589546313413627571150932200058689427497850411304269356670129443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-340233507485470474877842905955317603500570801380157564589546313413627571150932200058689427497850411304269356670129443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737448660604954239640122089701892479810982409817037295519623999012117632476070492987168995255781042093973553773769386717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH1)) = N3.frac (8737448660604954239640122089701892479810982409817037295519623999012117632476070492987168995255781042093973553773769386717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737448660604954239640122089701892479810982409817037295519623999012117632476070492987168995255781042093973553773769386717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737448660604954239640122089701892479810982409817037295519623999012117632476070492987168995255781042093973553773769386717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P01AtanDown ^ 2)) * q11EdgeS000G012082P01AtanH1)) = q11EdgeS000G012082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P01AtanDown ^ 2) 0 5 q11EdgeS000G012082P01AtanH1 q11EdgeS000G012082P01AtanH0 q11EdgeS000G012082P01AtanH1_exact hBridge33
theorem q11EdgeS000G012082P01AtanP0_exact : (q11EdgeS000G012082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G012082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_40d1e7089830f652 : q11EdgeS000G012082P01AtanP1 = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanP1_exact : (q11EdgeS000G012082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G012082P01AtanP1 = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_40d1e7089830f652
  have hBridge2 : q11EdgeS000G012082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5942010917 : Int) * (5942010917 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P01AtanDown ^ 2) = (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) := pow_two q11EdgeS000G012082P01AtanDown
  have hBridge10 : (q11EdgeS000G012082P01AtanDown ^ 2) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (35307493737747180889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P01AtanP0 * (q11EdgeS000G012082P01AtanDown ^ 2)) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35307493737747180889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (35307493737747180889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P01AtanP0 * (q11EdgeS000G012082P01AtanDown ^ 2)) = q11EdgeS000G012082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P01AtanDown ^ 2) 0 q11EdgeS000G012082P01AtanP0 q11EdgeS000G012082P01AtanP1 q11EdgeS000G012082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0b69866c4a56971e : q11EdgeS000G012082P01AtanP2 = N3.frac (1246619114041056394287105463666886830321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanP2_exact : (q11EdgeS000G012082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G012082P01AtanP2 = N3.frac (1246619114041056394287105463666886830321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0b69866c4a56971e
  have hBridge2 : q11EdgeS000G012082P01AtanP1 = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_40d1e7089830f652
  have hBridge3 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5942010917 : Int) * (5942010917 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P01AtanDown ^ 2) = (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) := pow_two q11EdgeS000G012082P01AtanDown
  have hBridge10 : (q11EdgeS000G012082P01AtanDown ^ 2) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35307493737747180889 : Int) * (35307493737747180889 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1246619114041056394287105463666886830321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P01AtanP1 * (q11EdgeS000G012082P01AtanDown ^ 2)) = N3.frac (1246619114041056394287105463666886830321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1246619114041056394287105463666886830321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1246619114041056394287105463666886830321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P01AtanP1 * (q11EdgeS000G012082P01AtanDown ^ 2)) = q11EdgeS000G012082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P01AtanDown ^ 2) 1 q11EdgeS000G012082P01AtanP1 q11EdgeS000G012082P01AtanP2 q11EdgeS000G012082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_72f1c680a84f0c33 : q11EdgeS000G012082P01AtanP3 = N3.frac (44014996562360537380029367637459661797425870901318636935369) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanP3_exact : (q11EdgeS000G012082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G012082P01AtanP3 = N3.frac (44014996562360537380029367637459661797425870901318636935369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_72f1c680a84f0c33
  have hBridge2 : q11EdgeS000G012082P01AtanP2 = N3.frac (1246619114041056394287105463666886830321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0b69866c4a56971e
  have hBridge3 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5942010917 : Int) * (5942010917 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P01AtanDown ^ 2) = (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) := pow_two q11EdgeS000G012082P01AtanDown
  have hBridge10 : (q11EdgeS000G012082P01AtanDown ^ 2) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1246619114041056394287105463666886830321 : Int) * (35307493737747180889 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (44014996562360537380029367637459661797425870901318636935369 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P01AtanP2 * (q11EdgeS000G012082P01AtanDown ^ 2)) = N3.frac (44014996562360537380029367637459661797425870901318636935369) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44014996562360537380029367637459661797425870901318636935369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (44014996562360537380029367637459661797425870901318636935369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P01AtanP2 * (q11EdgeS000G012082P01AtanDown ^ 2)) = q11EdgeS000G012082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P01AtanDown ^ 2) 2 q11EdgeS000G012082P01AtanP2 q11EdgeS000G012082P01AtanP3 q11EdgeS000G012082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b227c01ad71f40c4 : q11EdgeS000G012082P01AtanP4 = N3.frac (1554059215492508367742137776993805569260217039373518318768564331701590244963041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanP4_exact : (q11EdgeS000G012082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G012082P01AtanP4 = N3.frac (1554059215492508367742137776993805569260217039373518318768564331701590244963041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b227c01ad71f40c4
  have hBridge2 : q11EdgeS000G012082P01AtanP3 = N3.frac (44014996562360537380029367637459661797425870901318636935369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_72f1c680a84f0c33
  have hBridge3 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5942010917 : Int) * (5942010917 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P01AtanDown ^ 2) = (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) := pow_two q11EdgeS000G012082P01AtanDown
  have hBridge10 : (q11EdgeS000G012082P01AtanDown ^ 2) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44014996562360537380029367637459661797425870901318636935369 : Int) * (35307493737747180889 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1554059215492508367742137776993805569260217039373518318768564331701590244963041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P01AtanP3 * (q11EdgeS000G012082P01AtanDown ^ 2)) = N3.frac (1554059215492508367742137776993805569260217039373518318768564331701590244963041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1554059215492508367742137776993805569260217039373518318768564331701590244963041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1554059215492508367742137776993805569260217039373518318768564331701590244963041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P01AtanP3 * (q11EdgeS000G012082P01AtanDown ^ 2)) = q11EdgeS000G012082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P01AtanDown ^ 2) 3 q11EdgeS000G012082P01AtanP3 q11EdgeS000G012082P01AtanP4 q11EdgeS000G012082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3f61be5de55ad850 : q11EdgeS000G012082P01AtanP5 = N3.frac (54869936019090035910665957367249402251425548233674180483387908114510769409587350985919429746523449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanP5_exact : (q11EdgeS000G012082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G012082P01AtanP5 = N3.frac (54869936019090035910665957367249402251425548233674180483387908114510769409587350985919429746523449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f61be5de55ad850
  have hBridge2 : q11EdgeS000G012082P01AtanP4 = N3.frac (1554059215492508367742137776993805569260217039373518318768564331701590244963041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b227c01ad71f40c4
  have hBridge3 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5942010917 : Int) * (5942010917 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P01AtanDown ^ 2) = (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) := pow_two q11EdgeS000G012082P01AtanDown
  have hBridge10 : (q11EdgeS000G012082P01AtanDown ^ 2) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1554059215492508367742137776993805569260217039373518318768564331701590244963041 : Int) * (35307493737747180889 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (54869936019090035910665957367249402251425548233674180483387908114510769409587350985919429746523449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P01AtanP4 * (q11EdgeS000G012082P01AtanDown ^ 2)) = N3.frac (54869936019090035910665957367249402251425548233674180483387908114510769409587350985919429746523449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54869936019090035910665957367249402251425548233674180483387908114510769409587350985919429746523449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (54869936019090035910665957367249402251425548233674180483387908114510769409587350985919429746523449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P01AtanP4 * (q11EdgeS000G012082P01AtanDown ^ 2)) = q11EdgeS000G012082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P01AtanDown ^ 2) 4 q11EdgeS000G012082P01AtanP4 q11EdgeS000G012082P01AtanP5 q11EdgeS000G012082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_44547bfd96826795 : q11EdgeS000G012082P01AtanP6 = N3.frac (1937319922384609922929060195246040593516898751441181282562375252204544696664907053177300522994802479091519348283166161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanP6_exact : (q11EdgeS000G012082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G012082P01AtanP6 = N3.frac (1937319922384609922929060195246040593516898751441181282562375252204544696664907053177300522994802479091519348283166161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_44547bfd96826795
  have hBridge2 : q11EdgeS000G012082P01AtanP5 = N3.frac (54869936019090035910665957367249402251425548233674180483387908114510769409587350985919429746523449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f61be5de55ad850
  have hBridge3 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5942010917 : Int) * (5942010917 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (35307493737747180889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P01AtanDown ^ 2) = (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanDown) := pow_two q11EdgeS000G012082P01AtanDown
  have hBridge10 : (q11EdgeS000G012082P01AtanDown ^ 2) = N3.frac (35307493737747180889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54869936019090035910665957367249402251425548233674180483387908114510769409587350985919429746523449 : Int) * (35307493737747180889 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1937319922384609922929060195246040593516898751441181282562375252204544696664907053177300522994802479091519348283166161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P01AtanP5 * (q11EdgeS000G012082P01AtanDown ^ 2)) = N3.frac (1937319922384609922929060195246040593516898751441181282562375252204544696664907053177300522994802479091519348283166161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1937319922384609922929060195246040593516898751441181282562375252204544696664907053177300522994802479091519348283166161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1937319922384609922929060195246040593516898751441181282562375252204544696664907053177300522994802479091519348283166161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P01AtanP5 * (q11EdgeS000G012082P01AtanDown ^ 2)) = q11EdgeS000G012082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P01AtanDown ^ 2) 5 q11EdgeS000G012082P01AtanP5 q11EdgeS000G012082P01AtanP6 q11EdgeS000G012082P01AtanP5_exact hBridge19
def q11EdgeS000G012082P01AtanSeries : QI := ⟨((203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003 : Rat) / (45045 * 2 ^ 507)), ((203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G012082P01AtanShifted : QI := ⟨((203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003 : Rat) / (45045 * 2 ^ 507)), ((203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G012082P01AtanPositive : QI := ⟨((561572476718984857132163748790801536407397786432259883900143156988740228600846672321126338389881150615635737323429871730436108290303632362052191076745927931416715569632471 : Rat) / (859165191650390625 * 2 ^ 507)), ((561572476719312261637322631728388089879208315632719291270685032133065317120450502097384926668428554351208241008798916385928991135043033601227683499043121210478143591181097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G012082P01AtanValue : QI := ⟨((1715225267085 : Rat) / 1099511627776), ((1715225267087 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7edcc0f3973e11ca : q11EdgeS000G012082P01AtanSeries.lo = N3.frac (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec75cf22cb3cca39 : q11EdgeS000G012082P01AtanSeries.hi = N3.frac (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanSeries_exact : atser q11EdgeS000G012082P01AtanRatio = q11EdgeS000G012082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082P01AtanRatio q11EdgeS000G012082P01AtanDown q11EdgeS000G012082P01AtanUp q11EdgeS000G012082P01AtanH0 q11EdgeS000G012082P01AtanP6 q11EdgeS000G012082P01AtanSeries
    q11EdgeS000G012082P01AtanDown_exact q11EdgeS000G012082P01AtanUp_exact q11EdgeS000G012082P01AtanH0_exact q11EdgeS000G012082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P01AtanDown = N3.frac (5942010917) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G012082P01AtanUp = N3.frac (11884021835) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082P01AtanH0 = N3.frac (8737448660604954239640122089701892479810982409817037295519623999012117632476070492987168995255781042093973553773769386717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2b4387a167988cbd
  have hBridge7 : q11EdgeS000G012082P01AtanP6 = N3.frac (1937319922384609922929060195246040593516898751441181282562375252204544696664907053177300522994802479091519348283166161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_44547bfd96826795
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (5942010917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5942010917 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5942010917 : Int) * (8737448660604954239640122089701892479810982409817037295519623999012117632476070492987168995255781042093973553773769386717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (51918015328041665916227039608221498390597059575627803582573760989865200187461004610591330110733772159484027396433024244112808789489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanH0) = N3.frac (51918015328041665916227039608221498390597059575627803582573760989865200187461004610591330110733772159484027396433024244112808789489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5942010917 : Int) * (1937319922384609922929060195246040593516898751441181282562375252204544696664907053177300522994802479091519348283166161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11511576128530944834831004296702124707702571805047168664361695482050032904597331200769819244224925865020472209615298535986979637 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanP6) = N3.frac (11511576128530944834831004296702124707702571805047168664361695482050032904597331200769819244224925865020472209615298535986979637) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11511576128530944834831004296702124707702571805047168664361695482050032904597331200769819244224925865020472209615298535986979637 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (11511576128530944834831004296702124707702571805047168664361695482050032904597331200769819244224925865020472209615298535986979637 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanP6) / (13 : Rat)) = N3.frac (11511576128530944834831004296702124707702571805047168664361695482050032904597331200769819244224925865020472209615298535986979637) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((51918015328041665916227039608221498390597059575627803582573760989865200187461004610591330110733772159484027396433024244112808789489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (11511576128530944834831004296702124707702571805047168664361695482050032904597331200769819244224925865020472209615298535986979637 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanH0) - ((q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanP6) / (13 : Rat))) = N3.frac (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((51918015328041665916227039608221498390597059575627803582573760989865200187461004610591330110733772159484027396433024244112808789489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (11511576128530944834831004296702124707702571805047168664361695482050032904597331200769819244224925865020472209615298535986979637 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (203986345007957367528907052238535403672321011698916082509017320038683974291677585194760282338667930201643749247627721674907231998761898458176232333274040413 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanH0) + ((q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanP6) / (13 : Rat))) = N3.frac (203986345007957367528907052238535403672321011698916082509017320038683974291677585194760282338667930201643749247627721674907231998761898458176232333274040413) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11884021835 : Int) * 549755813888 - (5942010917 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G012082P01AtanUp - q11EdgeS000G012082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((203986345007957367528907052238535403672321011698916082509017320038683974291677585194760282338667930201643749247627721674907231998761898458176232333274040413 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanH0) + ((q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P01AtanUp - q11EdgeS000G012082P01AtanDown)) = N3.frac (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082P01AtanSeries.lo = N3.frac (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7edcc0f3973e11ca
  have hBridge52 : q11EdgeS000G012082P01AtanSeries.hi = N3.frac (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec75cf22cb3cca39
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanH0) - ((q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanP6) / (13 : Rat))) = q11EdgeS000G012082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanH0) + ((q11EdgeS000G012082P01AtanDown * q11EdgeS000G012082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P01AtanUp - q11EdgeS000G012082P01AtanDown)) = q11EdgeS000G012082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dca182001f33d8ba : q11EdgeS000G012082P01AtanShifted.lo = N3.frac (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11b6190dbe888794 : q11EdgeS000G012082P01AtanShifted.hi = N3.frac (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanShifted_exact : atanS q11EdgeS000G012082P01AtanReduced = q11EdgeS000G012082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082P01AtanReduced q11EdgeS000G012082P01AtanRatio q11EdgeS000G012082P01AtanIndex q11EdgeS000G012082P01AtanSeries q11EdgeS000G012082P01AtanShifted
    q11EdgeS000G012082P01AtanIndex_exact q11EdgeS000G012082P01AtanRatio_exact q11EdgeS000G012082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P01AtanSeries.lo = N3.frac (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7edcc0f3973e11ca
  have hBridge5 : q11EdgeS000G012082P01AtanSeries.hi = N3.frac (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec75cf22cb3cca39
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082P01AtanSeries.lo) = N3.frac (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082P01AtanSeries.hi) = N3.frac (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082P01AtanShifted.lo = N3.frac (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dca182001f33d8ba
  have hBridge17 : q11EdgeS000G012082P01AtanShifted.hi = N3.frac (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11b6190dbe888794
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082P01AtanSeries.lo) = q11EdgeS000G012082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082P01AtanSeries.hi) = q11EdgeS000G012082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a3b006e17bdcd871 : q11EdgeS000G012082P01AtanPositive.lo = N3.frac (561572476718984857132163748790801536407397786432259883900143156988740228600846672321126338389881150615635737323429871730436108290303632362052191076745927931416715569632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3d10ca21c30ef50 : q11EdgeS000G012082P01AtanPositive.hi = N3.frac (561572476719312261637322631728388089879208315632719291270685032133065317120450502097384926668428554351208241008798916385928991135043033601227683499043121210478143591181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P01AtanPositive_exact : atanP q11EdgeS000G012082P01AtanMagnitude = q11EdgeS000G012082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082P01AtanMagnitude q11EdgeS000G012082P01AtanReduced q11EdgeS000G012082P01AtanShifted q11EdgeS000G012082P01AtanPositive
    q11EdgeS000G012082P01AtanReduced_exact q11EdgeS000G012082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P01AtanMagnitude = N3.frac (1269594826113511286903) (13722358412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13722358412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13722358412499999999 rfl
  have hInt7 : (1 : Int) * 13722358412500000000 < (1269594826113511286903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255872467701011286902 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082P01AtanShifted.lo = N3.frac (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dca182001f33d8ba
  have hBridge24 : q11EdgeS000G012082P01AtanShifted.hi = N3.frac (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11b6190dbe888794
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (203986345025122792754613091064534432873496936533198993072535829009686260088348101549147042880454940505903392294611901864404761457786001737530912608130222173 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (561572476718984857132163748790801536407397786432259883900143156988740228600846672321126338389881150615635737323429871730436108290303632362052191076745927931416715569632471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P01AtanShifted.hi) = N3.frac (561572476718984857132163748790801536407397786432259883900143156988740228600846672321126338389881150615635737323429871730436108290303632362052191076745927931416715569632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (203986345007957367528906972463312832952873306320056306363293095659861365314798741168210591731939901342138527912780359196170987406889485824157377943505156003 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (561572476719312261637322631728388089879208315632719291270685032133065317120450502097384926668428554351208241008798916385928991135043033601227683499043121210478143591181097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P01AtanShifted.lo) = N3.frac (561572476719312261637322631728388089879208315632719291270685032133065317120450502097384926668428554351208241008798916385928991135043033601227683499043121210478143591181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082P01AtanPositive.lo = N3.frac (561572476718984857132163748790801536407397786432259883900143156988740228600846672321126338389881150615635737323429871730436108290303632362052191076745927931416715569632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3b006e17bdcd871
  have hBridge46 : q11EdgeS000G012082P01AtanPositive.hi = N3.frac (561572476719312261637322631728388089879208315632719291270685032133065317120450502097384926668428554351208241008798916385928991135043033601227683499043121210478143591181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3d10ca21c30ef50
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (561572476718984857132163748790801536407397786432259883900143156988740228600846672321126338389881150615635737323429871730436108290303632362052191076745927931416715569632471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (561572476718984857132163748790801536407397786432259883900143156988740228600846672321126338389881150615635737323429871730436108290303632362052191076745927931416715569632471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P01AtanShifted.hi) = q11EdgeS000G012082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (561572476719312261637322631728388089879208315632719291270685032133065317120450502097384926668428554351208241008798916385928991135043033601227683499043121210478143591181097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (561572476719312261637322631728388089879208315632719291270685032133065317120450502097384926668428554351208241008798916385928991135043033601227683499043121210478143591181097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P01AtanShifted.lo) = q11EdgeS000G012082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082P01AtanValue_exact : atanI q11EdgeS000G012082P01AtanArgument = q11EdgeS000G012082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082P01AtanArgument q11EdgeS000G012082P01AtanMagnitude q11EdgeS000G012082P01AtanPositive q11EdgeS000G012082P01AtanValue
    q11EdgeS000G012082P01AtanMagnitude_exact q11EdgeS000G012082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P01AtanArgument = N3.frac (1269594826113511286903) (13722358412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13722358412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13722358412499999999 rfl
  have hInt7 : (0 : Int) * 13722358412500000000 ≤ (1269594826113511286903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269594826113511286903 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P01AtanPositive.lo = N3.frac (561572476718984857132163748790801536407397786432259883900143156988740228600846672321126338389881150615635737323429871730436108290303632362052191076745927931416715569632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3b006e17bdcd871
  have hBridge10 : q11EdgeS000G012082P01AtanPositive.hi = N3.frac (561572476719312261637322631728388089879208315632719291270685032133065317120450502097384926668428554351208241008798916385928991135043033601227683499043121210478143591181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3d10ca21c30ef50
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715225267085 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (561572476718984857132163748790801536407397786432259883900143156988740228600846672321126338389881150615635737323429871730436108290303632362052191076745927931416715569632471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 316175539801361986417815129505397306293529480170546101308888807011582520649151002559276875971858806750035169581004720374603883449393532427389616377785425742201263275114496 rfl
  have hInt13 : (561572476718984857132163748790801536407397786432259883900143156988740228600846672321126338389881150615635737323429871730436108290303632362052191076745927931416715569632471 : Int) * 1099511627776 < ((1715225267085 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43809518628036720942400031367647624887131264370493579946665049619009146487198033878020246364128382602654504946646508625909278955658732050362296525689774257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G012082P01AtanPositive.lo) = N3.frac (1715225267085) 1099511627776 := root129_rdn_cert (1715225267085 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715225267087 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (561572476719312261637322631728388089879208315632719291270685032133065317120450502097384926668428554351208241008798916385928991135043033601227683499043121210478143591181097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 316175541780402447269223989312411466165971540626295551161567957485887817450500243367429335713858219765222739496366247576375256053778441315977882971227967210190240871350271 rfl
  have hInt17 : (561572476719312261637322631728388089879208315632719291270685032133065317120450502097384926668428554351208241008798916385928991135043033601227683499043121210478143591181097 : Int) * 1099511627776 ≤ (1715225267087 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43809516648996260090991171560633465014689203914744130093985899144703849685848793069867786622128969587466935031284981424137906351273823161774029932247232789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G012082P01AtanPositive.hi) = N3.frac (1715225267087) 1099511627776 := root129_rup_cert (1715225267087 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082P01AtanValue.lo = N3.frac (1715225267085) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G012082P01AtanValue.hi = N3.frac (1715225267087) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715225267085 : Int) * 1099511627776 = (1715225267085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082P01AtanPositive.lo) = q11EdgeS000G012082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715225267087 : Int) * 1099511627776 = (1715225267087 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082P01AtanPositive.hi) = q11EdgeS000G012082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082P01 : EV := ⟨⟨((-612973223975 : Rat) / 1099511627776), ((-153243305993 : Rat) / 274877906944)⟩, ⟨((1558377264969 : Rat) / 2199023255552), ((1558377264971 : Rat) / 2199023255552)⟩, ⟨((1715225267085 : Rat) / 1099511627776), ((1715225267087 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G012082P01AtU_exact : edge q11EdgeS000G012082P01U q11EdgeS000G012082Y = q11EdgeS000G012082P01 := by
  refine q11Edge082_exact q11EdgeS000G012082P01U q11EdgeS000G012082Y q11EdgeS000G012082P01LogArgument q11EdgeS000G012082P01AtanArgument q11EdgeS000G012082P01LogValue q11EdgeS000G012082P01AtanValue q11EdgeS000G012082P01
    q11EdgeS000G012082P01LogArgument_exact q11EdgeS000G012082P01AtanArgument_exact q11EdgeS000G012082P01LogValue_exact q11EdgeS000G012082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P01U = N3.frac (1269594826113511286903) (625057452182956422500) := rfl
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
  have hInt17 : 0 < (625057452182956422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625057452182956422499 rfl
  have hInt18 : (0 : Int) * 625057452182956422500 ≤ (1269594826113511286903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269594826113511286903 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082P01LogValue.lo = N3.frac (1558377264969) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G012082P01LogValue.hi = N3.frac (1558377264971) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1558377264969 : Int) * (2199023255552 : Int) = (1558377264969 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.lo) = N3.frac (1558377264969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1558377264971 : Int) * (2199023255552 : Int) = (1558377264971 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.hi) = N3.frac (1558377264971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082P01AtanValue.lo = N3.frac (1715225267085) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G012082P01AtanValue.hi = N3.frac (1715225267087) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1558377264969 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640645990583 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.lo) - (1 : Rat)) = N3.frac (-640645990583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1269594826113511286903 : Int) * (-640645990583 : Int) * (1374515873406403401334097182720000 : Int) = (-813360835014542074398323549234449 : Int) * 625057452182956422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.lo) - (1 : Rat))) = N3.frac (-813360835014542074398323549234449) (1374515873406403401334097182720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (148115934634310711350657024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (1715225267085 : Int) * (148115934634310711350657024 : Int) = (5072615489895777823828125 : Int) * 250022980873182569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082P01AtanValue.lo) = N3.frac (5072615489895777823828125) (148115934634310711350657024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (148115934634310711350657024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-813360835014542074398323549234449 : Int) * 148115934634310711350657024 + (5072615489895777823828125 : Int) * 1374515873406403401334097182720000) * (1374515873406403401334097182720000 : Int) = (-766286963268309256193198549234449 : Int) * 1374515873406403401334097182720000 * 148115934634310711350657024 := rfl
  have hBridge57 : ((q11EdgeS000G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P01AtanValue.lo)) = N3.frac (-766286963268309256193198549234449) (1374515873406403401334097182720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1558377264971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640645990581 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.hi) - (1 : Rat)) = N3.frac (-640645990581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1269594826113511286903 : Int) * (-640645990581 : Int) * (1374515873406403401334097182720000 : Int) = (-813360835012002884746096526660643 : Int) * 625057452182956422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.hi) - (1 : Rat))) = N3.frac (-813360835012002884746096526660643) (1374515873406403401334097182720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (1715225267087 : Int) * (4295362104395010629169053696 : Int) = (147105849207149086371171875 : Int) * 250022980873182569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082P01AtanValue.hi) = N3.frac (147105849207149086371171875) (4295362104395010629169053696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-813360835012002884746096526660643 : Int) * 4295362104395010629169053696 + (147105849207149086371171875 : Int) * 1374515873406403401334097182720000) * (1374515873406403401334097182720000 : Int) = (-766286963265715177107321526660643 : Int) * 1374515873406403401334097182720000 * 4295362104395010629169053696 := rfl
  have hBridge77 : ((q11EdgeS000G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P01AtanValue.hi)) = N3.frac (-766286963265715177107321526660643) (1374515873406403401334097182720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374515873406403401334097182720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-612973223975 : Int) * 1374515873406403401334097182720000 ≤ (-766286963268309256193198549234449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69427012815820179112361067544576 rfl
  have hInt80 : (-766286963268309256193198549234449 : Int) * 1099511627776 < ((-612973223975 : Int)+1) * 1374515873406403401334097182720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1305088860590583222221736115175423 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P01AtanValue.lo))) = N3.frac (-612973223975) 1099511627776 := root129_rdn_cert (-612973223975 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374515873406403401334097182720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-612973223972 : Int)-1) * 1374515873406403401334097182720000 < (-766286963265715177107321526660643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172615384295336559125898861740031 rfl
  have hInt84 : (-766286963265715177107321526660643 : Int) * 1099511627776 ≤ (-612973223972 : Int) * 1374515873406403401334097182720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1201900489111066842208198320979968 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P01AtanValue.hi))) = N3.frac (-612973223972) 1099511627776 := root129_rup_cert (-612973223972 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082P01.g.lo = N3.frac (-612973223975) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-612973223975 : Int) * 1099511627776 = (-612973223975 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P01AtanValue.lo))) = q11EdgeS000G012082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082P01.g.hi = N3.frac (-153243305993) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-612973223972 : Int) * 274877906944 = (-153243305993 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P01AtanValue.hi))) = q11EdgeS000G012082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082P01.l.lo = N3.frac (1558377264969) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1558377264969 : Int) * 2199023255552 = (1558377264969 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.lo) = q11EdgeS000G012082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082P01.l.hi = N3.frac (1558377264971) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1558377264971 : Int) * 2199023255552 = (1558377264971 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P01LogValue.hi) = q11EdgeS000G012082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082P01.a.lo = N3.frac (1715225267085) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1715225267085 : Int) * 1099511627776 = (1715225267085 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G012082P01AtanValue.lo = q11EdgeS000G012082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082P01.a.hi = N3.frac (1715225267087) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1715225267087 : Int) * 1099511627776 = (1715225267087 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G012082P01AtanValue.hi = q11EdgeS000G012082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082P01_exact : edge (q11EdgeS000G012082X - pinnedEdge 1) q11EdgeS000G012082Y = q11EdgeS000G012082P01 := by
  rw [q11EdgeS000G012082P01U_exact]
  exact q11EdgeS000G012082P01AtU_exact

end Li2Lean.P0.Q11Data
end
