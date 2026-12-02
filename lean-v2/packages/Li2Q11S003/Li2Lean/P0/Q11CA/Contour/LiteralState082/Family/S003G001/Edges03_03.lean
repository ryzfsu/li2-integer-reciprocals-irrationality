/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G001.Coordinates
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
def q11EdgeS003G001082P03U : Rat := ((2218286000342458104759 : Rat) / 1260918472210451361250)
def q11EdgeS003G001082P03LogArgument : Rat := ((4992364729463875018278029951515126218448081 : Rat) / 1589915393561538801759629795451978001562500)
def q11EdgeS003G001082P03AtanArgument : Rat := ((2218286000342458104759 : Rat) / 267529344462500000000)
theorem q11EdgeS003G001082P03U_exact : q11EdgeS003G001082X - pinnedEdge 3 = q11EdgeS003G001082P03U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260918472210451361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 32 - (20 : Int) * 5043673888841805445000) * (1260918472210451361250 : Int) = (2218286000342458104759 : Int) * 5043673888841805445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G001082X - pinnedEdge 3) = N3.frac (2218286000342458104759) (1260918472210451361250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082P03U = N3.frac (2218286000342458104759) (1260918472210451361250) := rfl
  have hInt9 : (1260918472210451361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260918472210451361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2218286000342458104759 : Int) * 1260918472210451361250 = (2218286000342458104759 : Int) * 1260918472210451361250 := rfl
  have hBridge12 : (q11EdgeS003G001082X - pinnedEdge 3) = q11EdgeS003G001082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082P03LogArgument_exact : q11EdgeS003G001082P03U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082P03LogArgument := by
  have hBridge1 : q11EdgeS003G001082P03U = N3.frac (2218286000342458104759) (1260918472210451361250) := rfl
  have hInt2 : (1260918472210451361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260918472210451361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1589915393561538801759629795451978001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218286000342458104759 : Int) * (2218286000342458104759 : Int) * (1589915393561538801759629795451978001562500 : Int) = (4920792779315340038864123701515126218448081 : Int) * 1260918472210451361250 * 1260918472210451361250 := rfl
  have hBridge6 : (q11EdgeS003G001082P03U * q11EdgeS003G001082P03U) = N3.frac (4920792779315340038864123701515126218448081) (1589915393561538801759629795451978001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03U ^ 2) = (q11EdgeS003G001082P03U * q11EdgeS003G001082P03U) := pow_two q11EdgeS003G001082P03U
  have hBridge8 : (q11EdgeS003G001082P03U ^ 2) = N3.frac (4920792779315340038864123701515126218448081) (1589915393561538801759629795451978001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt10 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214023475570000000 : Int) * (214023475570000000 : Int) * (1017545851879384833126163069089265921 : Int) = (45806048095062386824900000000000000 : Int) * 1008734777768361089 * 1008734777768361089 := rfl
  have hBridge14 : (q11EdgeS003G001082Y * q11EdgeS003G001082Y) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G001082Y ^ 2) = (q11EdgeS003G001082Y * q11EdgeS003G001082Y) := pow_two q11EdgeS003G001082Y
  have hBridge16 : (q11EdgeS003G001082Y ^ 2) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := hBridge15.trans hBridge14
  have hInt17 : (1589915393561538801759629795451978001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1589915393561538801759629795451978001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4920792779315340038864123701515126218448081 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 1589915393561538801759629795451978001562500) * (1589915393561538801759629795451978001562500 : Int) = (4992364729463875018278029951515126218448081 : Int) * 1589915393561538801759629795451978001562500 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082P03U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (4992364729463875018278029951515126218448081) (1589915393561538801759629795451978001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082P03LogArgument = N3.frac (4992364729463875018278029951515126218448081) (1589915393561538801759629795451978001562500) := rfl
  have hInt23 : (1589915393561538801759629795451978001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1589915393561538801759629795451978001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4992364729463875018278029951515126218448081 : Int) * 1589915393561538801759629795451978001562500 = (4992364729463875018278029951515126218448081 : Int) * 1589915393561538801759629795451978001562500 := rfl
  have hBridge26 : ((q11EdgeS003G001082P03U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082P03AtanArgument_exact : q11EdgeS003G001082P03U / q11EdgeS003G001082Y = q11EdgeS003G001082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G001082P03U = N3.frac (2218286000342458104759) (1260918472210451361250) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (1260918472210451361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267529344462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2218286000342458104759 : Int) * 1008734777768361089 * (267529344462500000000 : Int) = (2218286000342458104759 : Int) * 1260918472210451361250 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082P03U / q11EdgeS003G001082Y) = N3.frac (2218286000342458104759) (267529344462500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082P03AtanArgument = N3.frac (2218286000342458104759) (267529344462500000000) := rfl
  have hInt10 : (267529344462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (267529344462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2218286000342458104759 : Int) * 267529344462500000000 = (2218286000342458104759 : Int) * 267529344462500000000 := rfl
  have hBridge13 : (q11EdgeS003G001082P03U / q11EdgeS003G001082Y) = q11EdgeS003G001082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082P03LogK : Int := 2
def q11EdgeS003G001082P03LogDown : Rat := ((431560941259 : Rat) / 549755813888)
def q11EdgeS003G001082P03LogUp : Rat := ((863121882519 : Rat) / 1099511627776)
def q11EdgeS003G001082P03LogY : Rat := ((-118194872629 : Rat) / 981316755147)
theorem q11EdgeS003G001082P03LogK_exact : logRed q11EdgeS003G001082P03LogArgument = q11EdgeS003G001082P03LogK := by
  have hBridge1 : q11EdgeS003G001082P03LogArgument = N3.frac (4992364729463875018278029951515126218448081) (1589915393561538801759629795451978001562500) := rfl
  have hInt2 : (1589915393561538801759629795451978001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (90069998717493250129342673537149018848821 : Int) * 4992364729463875018278029951515126218448081 + (-282821517799629545020475553283683434046577 : Int) * 1589915393561538801759629795451978001562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082P03LogArgument.num = (4992364729463875018278029951515126218448081 : Int) ∧ q11EdgeS003G001082P03LogArgument.den = (1589915393561538801759629795451978001562500 : Nat) := N3.canonical hInt2 (90069998717493250129342673537149018848821) (-282821517799629545020475553283683434046577) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4992364729463875018278029951515126218448081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4992364729463875018278029951515126218448081 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4992364729463875018278029951515126218448081 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1589915393561538801759629795451978001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1589915393561538801759629795451978001562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1589915393561538801759629795451978001562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1589915393561538801759629795451978001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3179830787123077603519259590903956003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4992364729463875018278029951515126218448081 : Int) * 1 * (3179830787123077603519259590903956003125000 : Int) = (4992364729463875018278029951515126218448081 : Int) * 1589915393561538801759629795451978001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082P03LogArgument / pow2z (1 : Int)) = N3.frac (4992364729463875018278029951515126218448081) (3179830787123077603519259590903956003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3179830787123077603519259590903956003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3179830787123077603519259590903956003124999 rfl
  have hInt41 : (4 : Int) * 3179830787123077603519259590903956003125000 < (4992364729463875018278029951515126218448081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2257771039899314640757051490929554642844242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G001082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G001082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4992364729463875018278029951515126218448081 : Int) - (Nat.log2 1589915393561538801759629795451978001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G001082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G001082P03LogDown_exact : rdn (q11EdgeS003G001082P03LogArgument / pow2z q11EdgeS003G001082P03LogK) = q11EdgeS003G001082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G001082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P03LogArgument = N3.frac (4992364729463875018278029951515126218448081) (1589915393561538801759629795451978001562500) := rfl
  have hInt10 : (1589915393561538801759629795451978001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4992364729463875018278029951515126218448081 : Int) * 1 * (6359661574246155207038519181807912006250000 : Int) = (4992364729463875018278029951515126218448081 : Int) * 1589915393561538801759629795451978001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P03LogArgument / pow2z q11EdgeS003G001082P03LogK) = N3.frac (4992364729463875018278029951515126218448081) (6359661574246155207038519181807912006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6359661574246155207038519181807912006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (863121882518 : Int) * 6359661574246155207038519181807912006250000 ≤ (4992364729463875018278029951515126218448081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3586180112803744587780676430550719115997856 rfl
  have hInt18 : (4992364729463875018278029951515126218448081 : Int) * 1099511627776 < ((863121882518 : Int)+1) * 6359661574246155207038519181807912006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2773481461442410619257842751257192890252143 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082P03LogArgument / pow2z q11EdgeS003G001082P03LogK)) = N3.frac (863121882518) 1099511627776 := root129_rdn_cert (863121882518 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P03LogDown = N3.frac (431560941259) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863121882518 : Int) * 549755813888 = (431560941259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082P03LogArgument / pow2z q11EdgeS003G001082P03LogK)) = q11EdgeS003G001082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P03LogUp_exact : rup (q11EdgeS003G001082P03LogArgument / pow2z q11EdgeS003G001082P03LogK) = q11EdgeS003G001082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G001082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P03LogArgument = N3.frac (4992364729463875018278029951515126218448081) (1589915393561538801759629795451978001562500) := rfl
  have hInt10 : (1589915393561538801759629795451978001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4992364729463875018278029951515126218448081 : Int) * 1 * (6359661574246155207038519181807912006250000 : Int) = (4992364729463875018278029951515126218448081 : Int) * 1589915393561538801759629795451978001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P03LogArgument / pow2z q11EdgeS003G001082P03LogK) = N3.frac (4992364729463875018278029951515126218448081) (6359661574246155207038519181807912006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6359661574246155207038519181807912006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((863121882519 : Int)-1) * 6359661574246155207038519181807912006250000 < (4992364729463875018278029951515126218448081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3586180112803744587780676430550719115997855 rfl
  have hInt18 : (4992364729463875018278029951515126218448081 : Int) * 1099511627776 ≤ (863121882519 : Int) * 6359661574246155207038519181807912006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2773481461442410619257842751257192890252144 rfl
  have hBridge19 : (rup (q11EdgeS003G001082P03LogArgument / pow2z q11EdgeS003G001082P03LogK)) = N3.frac (863121882519) 1099511627776 := root129_rup_cert (863121882519 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P03LogUp = N3.frac (863121882519) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863121882519 : Int) * 1099511627776 = (863121882519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082P03LogArgument / pow2z q11EdgeS003G001082P03LogK)) = q11EdgeS003G001082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P03LogY_exact : logCoordinate q11EdgeS003G001082P03LogDown = q11EdgeS003G001082P03LogY := by
  have hBridge1 : q11EdgeS003G001082P03LogDown = N3.frac (431560941259) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((431560941259 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-118194872629 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082P03LogDown - (1 : Rat)) = N3.frac (-118194872629) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((431560941259 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (981316755147 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082P03LogDown + (1 : Rat)) = N3.frac (981316755147) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-118194872629 : Int) * 549755813888 * (981316755147 : Int) = (-118194872629 : Int) * 549755813888 * (981316755147 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082P03LogDown - (1 : Rat)) / (q11EdgeS003G001082P03LogDown + (1 : Rat))) = N3.frac (-118194872629) (981316755147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082P03LogDown = ((q11EdgeS003G001082P03LogDown - (1 : Rat)) / (q11EdgeS003G001082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082P03LogDown = N3.frac (-118194872629) (981316755147) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt23 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-118194872629 : Int) * 981316755147 = (-118194872629 : Int) * 981316755147 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082P03LogDown = q11EdgeS003G001082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082P03LogH0 : Rat := ((106793555540796384783457219661789065453906341677657169000009955296812953056894448875266862963482481804672879002144033652836 : Rat) / 106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955)
def q11EdgeS003G001082P03LogH1 : Rat := ((37110349749097905152157817091966854971847384777431995715376577184859659420042079664349126001923641 : Rat) / 110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995)
def q11EdgeS003G001082P03LogH2 : Rat := ((23160753435690550765610248456900672523845619894594028880614131979645083936 : Rat) / 114602676225497151325190215487123300213397500087758178824718376322483539555)
def q11EdgeS003G001082P03LogH3 : Rat := ((3439050974546503675125998486047590187437528137005 : Rat) / 23801609567560352489121272372487560593054369161279)
def q11EdgeS003G001082P03LogH4 : Rat := ((396982909796173276342684 : Rat) / 3530936104418202886969233)
def q11EdgeS003G001082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P03LogP1 : Rat := ((13970027915785533371641 : Rat) / 962982573932237150991609)
def q11EdgeS003G001082P03LogP2 : Rat := ((195161679967827093485594741394991677423032881 : Rat) / 927335437697156590485244378148865997131988408881)
def q11EdgeS003G001082P03LogP3 : Rat := ((2726414117242146810367322212815488318864591895650122392283935927721 : Rat) / 893007866692185594741741938860701040623876624060453341491312023292079529)
def q11EdgeS003G001082P03LogP4 : Rat := ((38088081327864563029366546973208899030416353365858530670094689800818905363619692407160161 : Rat) / 859951014008976992476155586581954533218996404037246930493491435423442223214448378792938039672161)
def q11EdgeS003G001082P03LogP5 : Rat := ((532091559408977671804341692541948537121651480345936375273613402624607586517477617824880071122554163640222394201 : Rat) / 828117840926001992604563898846985245292270830170138523253661919778000677436169200733607422660578616927301801562421897049)
def q11EdgeS003G001082P03LogP6 : Rat := ((7433333938697274653402613550786719241887790349526883556124557243505850049634814392472897981613997935118752715680050868314784936253841 : Rat) / 797463049974128318151648477457373220743207915385163690734199024837322087215637687026109919807060900087629392788399748962869675625064785260861841)
theorem q11EdgeS003G001082P03LogH6_exact : hsum (q11EdgeS003G001082P03LogY ^ 2) 6 0 = q11EdgeS003G001082P03LogH6 := by
  have hBridge1 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt2 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge6 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge8 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082P03LogH5_exact : hsum (q11EdgeS003G001082P03LogY ^ 2) 5 1 = q11EdgeS003G001082P03LogH5 := by
  have hBridge1 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt2 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge6 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge8 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13970027915785533371641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 962982573932237150991609 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH6)) = q11EdgeS003G001082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P03LogY ^ 2) 5 0 q11EdgeS003G001082P03LogH6 q11EdgeS003G001082P03LogH5 q11EdgeS003G001082P03LogH6_exact hBridge32
theorem q11EdgeS003G001082P03LogH4_exact : hsum (q11EdgeS003G001082P03LogY ^ 2) 4 2 = q11EdgeS003G001082P03LogH4 := by
  have hBridge1 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt2 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge6 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge8 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P03LogH4 = N3.frac (396982909796173276342684) (3530936104418202886969233) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10592808313254608660907699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13970027915785533371641 : Int) * (1 : Int) * (10592808313254608660907699 : Int) = (13970027915785533371641 : Int) * 962982573932237150991609 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH5) = N3.frac (13970027915785533371641) (10592808313254608660907699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10592808313254608660907699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3530936104418202886969233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10592808313254608660907699 + (13970027915785533371641 : Int) * 9) * (3530936104418202886969233 : Int) = (396982909796173276342684 : Int) * 9 * 10592808313254608660907699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH5)) = N3.frac (396982909796173276342684) (3530936104418202886969233) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3530936104418202886969233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3530936104418202886969233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (396982909796173276342684 : Int) * 3530936104418202886969233 = (396982909796173276342684 : Int) * 3530936104418202886969233 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH5)) = q11EdgeS003G001082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P03LogY ^ 2) 4 1 q11EdgeS003G001082P03LogH5 q11EdgeS003G001082P03LogH4 q11EdgeS003G001082P03LogH5_exact hBridge32
theorem q11EdgeS003G001082P03LogH3_exact : hsum (q11EdgeS003G001082P03LogY ^ 2) 3 3 = q11EdgeS003G001082P03LogH3 := by
  have hBridge1 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt2 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge6 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge8 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P03LogH3 = N3.frac (3439050974546503675125998486047590187437528137005) (23801609567560352489121272372487560593054369161279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P03LogH4 = N3.frac (396982909796173276342684) (3530936104418202886969233) := rfl
  have hInt19 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3530936104418202886969233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3400229938222907498445896053212508656150624165897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13970027915785533371641 : Int) * (396982909796173276342684 : Int) * (3400229938222907498445896053212508656150624165897 : Int) = (5545862331942310954300347547868790183843424444 : Int) * 962982573932237150991609 * 3530936104418202886969233 := rfl
  have hBridge23 : ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH4) = N3.frac (5545862331942310954300347547868790183843424444) (3400229938222907498445896053212508656150624165897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3400229938222907498445896053212508656150624165897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23801609567560352489121272372487560593054369161279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3400229938222907498445896053212508656150624165897 + (5545862331942310954300347547868790183843424444 : Int) * 7) * (23801609567560352489121272372487560593054369161279 : Int) = (3439050974546503675125998486047590187437528137005 : Int) * 7 * 3400229938222907498445896053212508656150624165897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH4)) = N3.frac (3439050974546503675125998486047590187437528137005) (23801609567560352489121272372487560593054369161279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23801609567560352489121272372487560593054369161279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23801609567560352489121272372487560593054369161279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3439050974546503675125998486047590187437528137005 : Int) * 23801609567560352489121272372487560593054369161279 = (3439050974546503675125998486047590187437528137005 : Int) * 23801609567560352489121272372487560593054369161279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH4)) = q11EdgeS003G001082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P03LogY ^ 2) 3 2 q11EdgeS003G001082P03LogH4 q11EdgeS003G001082P03LogH3 q11EdgeS003G001082P03LogH4_exact hBridge32
theorem q11EdgeS003G001082P03LogH2_exact : hsum (q11EdgeS003G001082P03LogY ^ 2) 2 4 = q11EdgeS003G001082P03LogH2 := by
  have hBridge1 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt2 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge6 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge8 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P03LogH2 = N3.frac (23160753435690550765610248456900672523845619894594028880614131979645083936) (114602676225497151325190215487123300213397500087758178824718376322483539555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P03LogH3 = N3.frac (3439050974546503675125998486047590187437528137005) (23801609567560352489121272372487560593054369161279) := rfl
  have hInt19 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23801609567560352489121272372487560593054369161279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22920535245099430265038043097424660042679500017551635764943675264496707911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13970027915785533371641 : Int) * (3439050974546503675125998486047590187437528137005 : Int) * (22920535245099430265038043097424660042679500017551635764943675264496707911 : Int) = (48043638118224100114441071895202496233223975408478623134091343029675205 : Int) * 962982573932237150991609 * 23801609567560352489121272372487560593054369161279 := rfl
  have hBridge23 : ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH3) = N3.frac (48043638118224100114441071895202496233223975408478623134091343029675205) (22920535245099430265038043097424660042679500017551635764943675264496707911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22920535245099430265038043097424660042679500017551635764943675264496707911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114602676225497151325190215487123300213397500087758178824718376322483539555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22920535245099430265038043097424660042679500017551635764943675264496707911 + (48043638118224100114441071895202496233223975408478623134091343029675205 : Int) * 5) * (114602676225497151325190215487123300213397500087758178824718376322483539555 : Int) = (23160753435690550765610248456900672523845619894594028880614131979645083936 : Int) * 5 * 22920535245099430265038043097424660042679500017551635764943675264496707911 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH3)) = N3.frac (23160753435690550765610248456900672523845619894594028880614131979645083936) (114602676225497151325190215487123300213397500087758178824718376322483539555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114602676225497151325190215487123300213397500087758178824718376322483539555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114602676225497151325190215487123300213397500087758178824718376322483539555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23160753435690550765610248456900672523845619894594028880614131979645083936 : Int) * 114602676225497151325190215487123300213397500087758178824718376322483539555 = (23160753435690550765610248456900672523845619894594028880614131979645083936 : Int) * 114602676225497151325190215487123300213397500087758178824718376322483539555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH3)) = q11EdgeS003G001082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P03LogY ^ 2) 2 3 q11EdgeS003G001082P03LogH3 q11EdgeS003G001082P03LogH2 q11EdgeS003G001082P03LogH3_exact hBridge32
theorem q11EdgeS003G001082P03LogH1_exact : hsum (q11EdgeS003G001082P03LogY ^ 2) 1 5 = q11EdgeS003G001082P03LogH1 := by
  have hBridge1 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt2 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge6 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge8 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P03LogH1 = N3.frac (37110349749097905152157817091966854971847384777431995715376577184859659420042079664349126001923641) (110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P03LogH2 = N3.frac (23160753435690550765610248456900672523845619894594028880614131979645083936) (114602676225497151325190215487123300213397500087758178824718376322483539555) := rfl
  have hInt19 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114602676225497151325190215487123300213397500087758178824718376322483539555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13970027915785533371641 : Int) * (23160753435690550765610248456900672523845619894594028880614131979645083936 : Int) * (110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995 : Int) = (323556372047222696233383665961022161923649715838654799821665780634630982535121238206776527058976 : Int) * 962982573932237150991609 * 114602676225497151325190215487123300213397500087758178824718376322483539555 := rfl
  have hBridge23 : ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH2) = N3.frac (323556372047222696233383665961022161923649715838654799821665780634630982535121238206776527058976) (110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995 + (323556372047222696233383665961022161923649715838654799821665780634630982535121238206776527058976 : Int) * 3) * (110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995 : Int) = (37110349749097905152157817091966854971847384777431995715376577184859659420042079664349126001923641 : Int) * 3 * 110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH2)) = N3.frac (37110349749097905152157817091966854971847384777431995715376577184859659420042079664349126001923641) (110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37110349749097905152157817091966854971847384777431995715376577184859659420042079664349126001923641 : Int) * 110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995 = (37110349749097905152157817091966854971847384777431995715376577184859659420042079664349126001923641 : Int) * 110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH2)) = q11EdgeS003G001082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P03LogY ^ 2) 1 4 q11EdgeS003G001082P03LogH2 q11EdgeS003G001082P03LogH1 q11EdgeS003G001082P03LogH2_exact hBridge32
theorem q11EdgeS003G001082P03LogH0_exact : hsum (q11EdgeS003G001082P03LogY ^ 2) 0 6 = q11EdgeS003G001082P03LogH0 := by
  have hBridge1 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt2 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge6 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge8 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P03LogH0 = N3.frac (106793555540796384783457219661789065453906341677657169000009955296812953056894448875266862963482481804672879002144033652836) (106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P03LogH1 = N3.frac (37110349749097905152157817091966854971847384777431995715376577184859659420042079664349126001923641) (110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995) := rfl
  have hInt19 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13970027915785533371641 : Int) * (37110349749097905152157817091966854971847384777431995715376577184859659420042079664349126001923641 : Int) * (106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955 : Int) = (518432621959462399204852643092625641398251805822725182456675591969532785919401447787243722041559299002481134966556864881 : Int) * 962982573932237150991609 * 110360380131152047367773300278017498429771205184780022746664734212675085312520875278427048424593995 := rfl
  have hBridge23 : ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH1) = N3.frac (518432621959462399204852643092625641398251805822725182456675591969532785919401447787243722041559299002481134966556864881) (106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955 + (518432621959462399204852643092625641398251805822725182456675591969532785919401447787243722041559299002481134966556864881 : Int) * 1) * (106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955 : Int) = (106793555540796384783457219661789065453906341677657169000009955296812953056894448875266862963482481804672879002144033652836 : Int) * 1 * 106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH1)) = N3.frac (106793555540796384783457219661789065453906341677657169000009955296812953056894448875266862963482481804672879002144033652836) (106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106793555540796384783457219661789065453906341677657169000009955296812953056894448875266862963482481804672879002144033652836 : Int) * 106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955 = (106793555540796384783457219661789065453906341677657169000009955296812953056894448875266862963482481804672879002144033652836 : Int) * 106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P03LogY ^ 2) * q11EdgeS003G001082P03LogH1)) = q11EdgeS003G001082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P03LogY ^ 2) 0 5 q11EdgeS003G001082P03LogH1 q11EdgeS003G001082P03LogH0 q11EdgeS003G001082P03LogH1_exact hBridge32
theorem q11EdgeS003G001082P03LogP0_exact : (q11EdgeS003G001082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P03LogP0 := by
  have hBridge1 : q11EdgeS003G001082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082P03LogP1_exact : (q11EdgeS003G001082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P03LogP1 := by
  have hBridge1 : q11EdgeS003G001082P03LogP1 = N3.frac (13970027915785533371641) (962982573932237150991609) := rfl
  have hBridge2 : q11EdgeS003G001082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt4 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge8 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge10 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13970027915785533371641 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 1 * 962982573932237150991609 := rfl
  have hBridge15 : (q11EdgeS003G001082P03LogP0 * (q11EdgeS003G001082P03LogY ^ 2)) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13970027915785533371641 : Int) * 962982573932237150991609 = (13970027915785533371641 : Int) * 962982573932237150991609 := rfl
  have hBridge19 : (q11EdgeS003G001082P03LogP0 * (q11EdgeS003G001082P03LogY ^ 2)) = q11EdgeS003G001082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P03LogY ^ 2) 0 q11EdgeS003G001082P03LogP0 q11EdgeS003G001082P03LogP1 q11EdgeS003G001082P03LogP0_exact hBridge19
theorem q11EdgeS003G001082P03LogP2_exact : (q11EdgeS003G001082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P03LogP2 := by
  have hBridge1 : q11EdgeS003G001082P03LogP2 = N3.frac (195161679967827093485594741394991677423032881) (927335437697156590485244378148865997131988408881) := rfl
  have hBridge2 : q11EdgeS003G001082P03LogP1 = N3.frac (13970027915785533371641) (962982573932237150991609) := rfl
  have hBridge3 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt4 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge8 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge10 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge9.trans hBridge8
  have hInt11 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927335437697156590485244378148865997131988408881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13970027915785533371641 : Int) * (13970027915785533371641 : Int) * (927335437697156590485244378148865997131988408881 : Int) = (195161679967827093485594741394991677423032881 : Int) * 962982573932237150991609 * 962982573932237150991609 := rfl
  have hBridge15 : (q11EdgeS003G001082P03LogP1 * (q11EdgeS003G001082P03LogY ^ 2)) = N3.frac (195161679967827093485594741394991677423032881) (927335437697156590485244378148865997131988408881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927335437697156590485244378148865997131988408881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927335437697156590485244378148865997131988408881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195161679967827093485594741394991677423032881 : Int) * 927335437697156590485244378148865997131988408881 = (195161679967827093485594741394991677423032881 : Int) * 927335437697156590485244378148865997131988408881 := rfl
  have hBridge19 : (q11EdgeS003G001082P03LogP1 * (q11EdgeS003G001082P03LogY ^ 2)) = q11EdgeS003G001082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P03LogY ^ 2) 1 q11EdgeS003G001082P03LogP1 q11EdgeS003G001082P03LogP2 q11EdgeS003G001082P03LogP1_exact hBridge19
theorem q11EdgeS003G001082P03LogP3_exact : (q11EdgeS003G001082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P03LogP3 := by
  have hBridge1 : q11EdgeS003G001082P03LogP3 = N3.frac (2726414117242146810367322212815488318864591895650122392283935927721) (893007866692185594741741938860701040623876624060453341491312023292079529) := rfl
  have hBridge2 : q11EdgeS003G001082P03LogP2 = N3.frac (195161679967827093485594741394991677423032881) (927335437697156590485244378148865997131988408881) := rfl
  have hBridge3 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt4 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge8 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge10 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge9.trans hBridge8
  have hInt11 : (927335437697156590485244378148865997131988408881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (893007866692185594741741938860701040623876624060453341491312023292079529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195161679967827093485594741394991677423032881 : Int) * (13970027915785533371641 : Int) * (893007866692185594741741938860701040623876624060453341491312023292079529 : Int) = (2726414117242146810367322212815488318864591895650122392283935927721 : Int) * 927335437697156590485244378148865997131988408881 * 962982573932237150991609 := rfl
  have hBridge15 : (q11EdgeS003G001082P03LogP2 * (q11EdgeS003G001082P03LogY ^ 2)) = N3.frac (2726414117242146810367322212815488318864591895650122392283935927721) (893007866692185594741741938860701040623876624060453341491312023292079529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (893007866692185594741741938860701040623876624060453341491312023292079529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (893007866692185594741741938860701040623876624060453341491312023292079529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2726414117242146810367322212815488318864591895650122392283935927721 : Int) * 893007866692185594741741938860701040623876624060453341491312023292079529 = (2726414117242146810367322212815488318864591895650122392283935927721 : Int) * 893007866692185594741741938860701040623876624060453341491312023292079529 := rfl
  have hBridge19 : (q11EdgeS003G001082P03LogP2 * (q11EdgeS003G001082P03LogY ^ 2)) = q11EdgeS003G001082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P03LogY ^ 2) 2 q11EdgeS003G001082P03LogP2 q11EdgeS003G001082P03LogP3 q11EdgeS003G001082P03LogP2_exact hBridge19
theorem q11EdgeS003G001082P03LogP4_exact : (q11EdgeS003G001082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P03LogP4 := by
  have hBridge1 : q11EdgeS003G001082P03LogP4 = N3.frac (38088081327864563029366546973208899030416353365858530670094689800818905363619692407160161) (859951014008976992476155586581954533218996404037246930493491435423442223214448378792938039672161) := rfl
  have hBridge2 : q11EdgeS003G001082P03LogP3 = N3.frac (2726414117242146810367322212815488318864591895650122392283935927721) (893007866692185594741741938860701040623876624060453341491312023292079529) := rfl
  have hBridge3 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt4 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge8 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge10 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge9.trans hBridge8
  have hInt11 : (893007866692185594741741938860701040623876624060453341491312023292079529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (859951014008976992476155586581954533218996404037246930493491435423442223214448378792938039672161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2726414117242146810367322212815488318864591895650122392283935927721 : Int) * (13970027915785533371641 : Int) * (859951014008976992476155586581954533218996404037246930493491435423442223214448378792938039672161 : Int) = (38088081327864563029366546973208899030416353365858530670094689800818905363619692407160161 : Int) * 893007866692185594741741938860701040623876624060453341491312023292079529 * 962982573932237150991609 := rfl
  have hBridge15 : (q11EdgeS003G001082P03LogP3 * (q11EdgeS003G001082P03LogY ^ 2)) = N3.frac (38088081327864563029366546973208899030416353365858530670094689800818905363619692407160161) (859951014008976992476155586581954533218996404037246930493491435423442223214448378792938039672161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (859951014008976992476155586581954533218996404037246930493491435423442223214448378792938039672161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (859951014008976992476155586581954533218996404037246930493491435423442223214448378792938039672161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38088081327864563029366546973208899030416353365858530670094689800818905363619692407160161 : Int) * 859951014008976992476155586581954533218996404037246930493491435423442223214448378792938039672161 = (38088081327864563029366546973208899030416353365858530670094689800818905363619692407160161 : Int) * 859951014008976992476155586581954533218996404037246930493491435423442223214448378792938039672161 := rfl
  have hBridge19 : (q11EdgeS003G001082P03LogP3 * (q11EdgeS003G001082P03LogY ^ 2)) = q11EdgeS003G001082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P03LogY ^ 2) 3 q11EdgeS003G001082P03LogP3 q11EdgeS003G001082P03LogP4 q11EdgeS003G001082P03LogP3_exact hBridge19
theorem q11EdgeS003G001082P03LogP5_exact : (q11EdgeS003G001082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P03LogP5 := by
  have hBridge1 : q11EdgeS003G001082P03LogP5 = N3.frac (532091559408977671804341692541948537121651480345936375273613402624607586517477617824880071122554163640222394201) (828117840926001992604563898846985245292270830170138523253661919778000677436169200733607422660578616927301801562421897049) := rfl
  have hBridge2 : q11EdgeS003G001082P03LogP4 = N3.frac (38088081327864563029366546973208899030416353365858530670094689800818905363619692407160161) (859951014008976992476155586581954533218996404037246930493491435423442223214448378792938039672161) := rfl
  have hBridge3 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt4 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge8 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge10 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge9.trans hBridge8
  have hInt11 : (859951014008976992476155586581954533218996404037246930493491435423442223214448378792938039672161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (828117840926001992604563898846985245292270830170138523253661919778000677436169200733607422660578616927301801562421897049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38088081327864563029366546973208899030416353365858530670094689800818905363619692407160161 : Int) * (13970027915785533371641 : Int) * (828117840926001992604563898846985245292270830170138523253661919778000677436169200733607422660578616927301801562421897049 : Int) = (532091559408977671804341692541948537121651480345936375273613402624607586517477617824880071122554163640222394201 : Int) * 859951014008976992476155586581954533218996404037246930493491435423442223214448378792938039672161 * 962982573932237150991609 := rfl
  have hBridge15 : (q11EdgeS003G001082P03LogP4 * (q11EdgeS003G001082P03LogY ^ 2)) = N3.frac (532091559408977671804341692541948537121651480345936375273613402624607586517477617824880071122554163640222394201) (828117840926001992604563898846985245292270830170138523253661919778000677436169200733607422660578616927301801562421897049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (828117840926001992604563898846985245292270830170138523253661919778000677436169200733607422660578616927301801562421897049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (828117840926001992604563898846985245292270830170138523253661919778000677436169200733607422660578616927301801562421897049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (532091559408977671804341692541948537121651480345936375273613402624607586517477617824880071122554163640222394201 : Int) * 828117840926001992604563898846985245292270830170138523253661919778000677436169200733607422660578616927301801562421897049 = (532091559408977671804341692541948537121651480345936375273613402624607586517477617824880071122554163640222394201 : Int) * 828117840926001992604563898846985245292270830170138523253661919778000677436169200733607422660578616927301801562421897049 := rfl
  have hBridge19 : (q11EdgeS003G001082P03LogP4 * (q11EdgeS003G001082P03LogY ^ 2)) = q11EdgeS003G001082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P03LogY ^ 2) 4 q11EdgeS003G001082P03LogP4 q11EdgeS003G001082P03LogP5 q11EdgeS003G001082P03LogP4_exact hBridge19
theorem q11EdgeS003G001082P03LogP6_exact : (q11EdgeS003G001082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P03LogP6 := by
  have hBridge1 : q11EdgeS003G001082P03LogP6 = N3.frac (7433333938697274653402613550786719241887790349526883556124557243505850049634814392472897981613997935118752715680050868314784936253841) (797463049974128318151648477457373220743207915385163690734199024837322087215637687026109919807060900087629392788399748962869675625064785260861841) := rfl
  have hBridge2 : q11EdgeS003G001082P03LogP5 = N3.frac (532091559408977671804341692541948537121651480345936375273613402624607586517477617824880071122554163640222394201) (828117840926001992604563898846985245292270830170138523253661919778000677436169200733607422660578616927301801562421897049) := rfl
  have hBridge3 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hInt4 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge8 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge10 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge9.trans hBridge8
  have hInt11 : (828117840926001992604563898846985245292270830170138523253661919778000677436169200733607422660578616927301801562421897049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (797463049974128318151648477457373220743207915385163690734199024837322087215637687026109919807060900087629392788399748962869675625064785260861841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (532091559408977671804341692541948537121651480345936375273613402624607586517477617824880071122554163640222394201 : Int) * (13970027915785533371641 : Int) * (797463049974128318151648477457373220743207915385163690734199024837322087215637687026109919807060900087629392788399748962869675625064785260861841 : Int) = (7433333938697274653402613550786719241887790349526883556124557243505850049634814392472897981613997935118752715680050868314784936253841 : Int) * 828117840926001992604563898846985245292270830170138523253661919778000677436169200733607422660578616927301801562421897049 * 962982573932237150991609 := rfl
  have hBridge15 : (q11EdgeS003G001082P03LogP5 * (q11EdgeS003G001082P03LogY ^ 2)) = N3.frac (7433333938697274653402613550786719241887790349526883556124557243505850049634814392472897981613997935118752715680050868314784936253841) (797463049974128318151648477457373220743207915385163690734199024837322087215637687026109919807060900087629392788399748962869675625064785260861841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (797463049974128318151648477457373220743207915385163690734199024837322087215637687026109919807060900087629392788399748962869675625064785260861841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (797463049974128318151648477457373220743207915385163690734199024837322087215637687026109919807060900087629392788399748962869675625064785260861841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7433333938697274653402613550786719241887790349526883556124557243505850049634814392472897981613997935118752715680050868314784936253841 : Int) * 797463049974128318151648477457373220743207915385163690734199024837322087215637687026109919807060900087629392788399748962869675625064785260861841 = (7433333938697274653402613550786719241887790349526883556124557243505850049634814392472897981613997935118752715680050868314784936253841 : Int) * 797463049974128318151648477457373220743207915385163690734199024837322087215637687026109919807060900087629392788399748962869675625064785260861841 := rfl
  have hBridge19 : (q11EdgeS003G001082P03LogP5 * (q11EdgeS003G001082P03LogY ^ 2)) = q11EdgeS003G001082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P03LogY ^ 2) 5 q11EdgeS003G001082P03LogP5 q11EdgeS003G001082P03LogP6 q11EdgeS003G001082P03LogP5_exact hBridge19
def q11EdgeS003G001082P03LogPositive : QI := ⟨((629046483579 : Rat) / 549755813888), ((629046483583 : Rat) / 549755813888)⟩
theorem q11EdgeS003G001082P03LogPositive_exact : logPos q11EdgeS003G001082P03LogArgument q11EdgeS003G001082P03LogK = q11EdgeS003G001082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082P03LogArgument q11EdgeS003G001082P03LogK q11EdgeS003G001082P03LogDown q11EdgeS003G001082P03LogUp q11EdgeS003G001082P03LogY q11EdgeS003G001082P03LogH0 q11EdgeS003G001082P03LogP6 q11EdgeS003G001082P03LogPositive
    q11EdgeS003G001082P03LogDown_exact q11EdgeS003G001082P03LogUp_exact q11EdgeS003G001082P03LogY_exact q11EdgeS003G001082P03LogH0_exact q11EdgeS003G001082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P03LogDown = N3.frac (431560941259) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G001082P03LogUp = N3.frac (863121882519) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082P03LogY = N3.frac (-118194872629) (981316755147) := rfl
  have hBridge7 : q11EdgeS003G001082P03LogH0 = N3.frac (106793555540796384783457219661789065453906341677657169000009955296812953056894448875266862963482481804672879002144033652836) (106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955) := rfl
  have hBridge8 : q11EdgeS003G001082P03LogP6 = N3.frac (7433333938697274653402613550786719241887790349526883556124557243505850049634814392472897981613997935118752715680050868314784936253841) (797463049974128318151648477457373220743207915385163690734199024837322087215637687026109919807060900087629392788399748962869675625064785260861841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (431560941259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431560941258 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (981316755147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981316755146 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-118194872629 : Int) * 1 < (0 : Int) * 981316755147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118194872628 rfl
  have hBridge16 : q11EdgeS003G001082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G001082P03LogY) = N3.frac (118194872629) (981316755147) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-118194872629) (981316755147))
  have hInt18 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-118194872629 : Int) * (106793555540796384783457219661789065453906341677657169000009955296812953056894448875266862963482481804672879002144033652836 : Int) * (104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385 : Int) = (-12622450694742465912704399824195633049589404125086043265084903966038790876196995575109319176353209415176120990669142675509240624625844 : Int) * 981316755147 * 106275122918836922384252367018696439812508089871834443817553279704843420270975047427479619241440922505670397867177476787955 := rfl
  have hBridge22 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogH0) = N3.frac (-12622450694742465912704399824195633049589404125086043265084903966038790876196995575109319176353209415176120990669142675509240624625844) (104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12622450694742465912704399824195633049589404125086043265084903966038790876196995575109319176353209415176120990669142675509240624625844 : Int) * (104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385 : Int) = (-25244901389484931825408799648391266099178808250172086530169807932077581752393991150218638352706418830352241981338285351018481249251688 : Int) * 1 * 104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogH0)) = N3.frac (-25244901389484931825408799648391266099178808250172086530169807932077581752393991150218638352706418830352241981338285351018481249251688) (104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (797463049974128318151648477457373220743207915385163690734199024837322087215637687026109919807060900087629392788399748962869675625064785260861841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (782563852550241503468380144567452465989857343265334971696726817115452570167362907108866526771213386773009643686614364034952648669833014053845293746792645627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118194872629 : Int) * (7433333938697274653402613550786719241887790349526883556124557243505850049634814392472897981613997935118752715680050868314784936253841 : Int) * (782563852550241503468380144567452465989857343265334971696726817115452570167362907108866526771213386773009643686614364034952648669833014053845293746792645627 : Int) = (878581958093147271848352030090945703539710821872585392327456616255193284032960215082390193271377669784829983219151463496706857418050621407017989 : Int) * 981316755147 * 797463049974128318151648477457373220743207915385163690734199024837322087215637687026109919807060900087629392788399748962869675625064785260861841 := rfl
  have hBridge32 : ((-q11EdgeS003G001082P03LogY) * q11EdgeS003G001082P03LogP6) = N3.frac (878581958093147271848352030090945703539710821872585392327456616255193284032960215082390193271377669784829983219151463496706857418050621407017989) (782563852550241503468380144567452465989857343265334971696726817115452570167362907108866526771213386773009643686614364034952648669833014053845293746792645627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (981316755147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-118194872629 : Int) * (-118194872629 : Int) * (962982573932237150991609 : Int) = (13970027915785533371641 : Int) * 981316755147 * 981316755147 := rfl
  have hBridge37 : (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) = N3.frac (13970027915785533371641) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G001082P03LogY ^ 2) = (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogY) := pow_two q11EdgeS003G001082P03LogY
  have hBridge39 : (q11EdgeS003G001082P03LogY ^ 2) = N3.frac (13970027915785533371641) (962982573932237150991609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 962982573932237150991609 - (13970027915785533371641 : Int) * 1) * (962982573932237150991609 : Int) = (949012546016451617619968 : Int) * 1 * 962982573932237150991609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G001082P03LogY ^ 2)) = N3.frac (949012546016451617619968) (962982573932237150991609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (782563852550241503468380144567452465989857343265334971696726817115452570167362907108866526771213386773009643686614364034952648669833014053845293746792645627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (962982573932237150991609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (771211166466452786728840849359747470786282375365597144506807377396565739376118386977676242765120402773016841574034559953330730727275873882082452496401301504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (949012546016451617619968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (878581958093147271848352030090945703539710821872585392327456616255193284032960215082390193271377669784829983219151463496706857418050621407017989 : Int) * 962982573932237150991609 * (771211166466452786728840849359747470786282375365597144506807377396565739376118386977676242765120402773016841574034559953330730727275873882082452496401301504 : Int) = (878581958093147271848352030090945703539710821872585392327456616255193284032960215082390193271377669784829983219151463496706857418050621407017989 : Int) * 782563852550241503468380144567452465989857343265334971696726817115452570167362907108866526771213386773009643686614364034952648669833014053845293746792645627 * (949012546016451617619968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G001082P03LogY) * q11EdgeS003G001082P03LogP6) / ((1 : Rat) - (q11EdgeS003G001082P03LogY ^ 2))) = N3.frac (878581958093147271848352030090945703539710821872585392327456616255193284032960215082390193271377669784829983219151463496706857418050621407017989) (771211166466452786728840849359747470786282375365597144506807377396565739376118386977676242765120402773016841574034559953330730727275873882082452496401301504) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (771211166466452786728840849359747470786282375365597144506807377396565739376118386977676242765120402773016841574034559953330730727275873882082452496401301504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (385605583233226393364420424679873735393141187682798572253403688698282869688059193488838121382560201386508420787017279976665365363637936941041226248200650752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (878581958093147271848352030090945703539710821872585392327456616255193284032960215082390193271377669784829983219151463496706857418050621407017989 : Int) * (385605583233226393364420424679873735393141187682798572253403688698282869688059193488838121382560201386508420787017279976665365363637936941041226248200650752 : Int) = (878581958093147271848352030090945703539710821872585392327456616255193284032960215082390193271377669784829983219151463496706857418050621407017989 : Int) * 1 * 771211166466452786728840849359747470786282375365597144506807377396565739376118386977676242765120402773016841574034559953330730727275873882082452496401301504 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G001082P03LogY) * q11EdgeS003G001082P03LogP6) / ((1 : Rat) - (q11EdgeS003G001082P03LogY ^ 2)))) = N3.frac (878581958093147271848352030090945703539710821872585392327456616255193284032960215082390193271377669784829983219151463496706857418050621407017989) (385605583233226393364420424679873735393141187682798572253403688698282869688059193488838121382560201386508420787017279976665365363637936941041226248200650752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G001082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G001082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G001082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G001082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((863121882519 : Int) * 549755813888 - (431560941259 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G001082P03LogUp - q11EdgeS003G001082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (863121882518 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (431560941259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (863121882518 : Int) = (1 : Int) * 1099511627776 * (431560941259 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G001082P03LogUp - q11EdgeS003G001082P03LogDown) / q11EdgeS003G001082P03LogDown) = N3.frac (1) (863121882518) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (385605583233226393364420424679873735393141187682798572253403688698282869688059193488838121382560201386508420787017279976665365363637936941041226248200650752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25244901389484931825408799648391266099178808250172086530169807932077581752393991150218638352706418830352241981338285351018481249251688 : Int) * 385605583233226393364420424679873735393141187682798572253403688698282869688059193488838121382560201386508420787017279976665365363637936941041226248200650752 - (878581958093147271848352030090945703539710821872585392327456616255193284032960215082390193271377669784829983219151463496706857418050621407017989 : Int) * 104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385) * (21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360 : Int) = (-5133798887527468917291102541827937411467561971515589881978573764337976191471388704167807258785563375185763401368272820040339750090234390646330803616435954963 : Int) * 104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385 * 385605583233226393364420424679873735393141187682798572253403688698282869688059193488838121382560201386508420787017279976665365363637936941041226248200650752 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P03LogY) * q11EdgeS003G001082P03LogP6) / ((1 : Rat) - (q11EdgeS003G001082P03LogY ^ 2))))) = N3.frac (-5133798887527468917291102541827937411467561971515589881978573764337976191471388704167807258785563375185763401368272820040339750090234390646330803616435954963) (21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G001082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2022581775458092845444023452510171456014896900420562884706230438080364020618749202908143680194932086587711633995623626586589345455177930045820946087936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5133798887527468917291102541827937411467561971515589881978573764337976191471388704167807258785563375185763401368272820040339750090234390646330803616435954963 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360) * (2022581775458092845444023452510171456014896900420562884706230438080364020618749202908143680194932086587711633995623626586589345455177930045820946087936000000000000000000000 : Int) = (2314296495758418319258846734729000873025891042312329784932205611891974445229115063940513402570690426552608027123138808679112822794781349960878931795292644663305704720614749 : Int) * 21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P03LogY) * q11EdgeS003G001082P03LogP6) / ((1 : Rat) - (q11EdgeS003G001082P03LogY ^ 2))))) + ((q11EdgeS003G001082P03LogK : Rat) * L2.lo)) = N3.frac (2314296495758418319258846734729000873025891042312329784932205611891974445229115063940513402570690426552608027123138808679112822794781349960878931795292644663305704720614749) (2022581775458092845444023452510171456014896900420562884706230438080364020618749202908143680194932086587711633995623626586589345455177930045820946087936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (385605583233226393364420424679873735393141187682798572253403688698282869688059193488838121382560201386508420787017279976665365363637936941041226248200650752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25244901389484931825408799648391266099178808250172086530169807932077581752393991150218638352706418830352241981338285351018481249251688 : Int) * 385605583233226393364420424679873735393141187682798572253403688698282869688059193488838121382560201386508420787017279976665365363637936941041226248200650752 + (878581958093147271848352030090945703539710821872585392327456616255193284032960215082390193271377669784829983219151463496706857418050621407017989 : Int) * 104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385) * (21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360 : Int) = (-5133798887430824901900856341924618688157557944126221691572589371181955963683317442924181635126500453925911857691941521886233089105596636330345235261663976173 : Int) * 104289558775561620117370423494341312598611623816715631515430859720744635080026437007338729754485871625962759542911071017118912773854385 * 385605583233226393364420424679873735393141187682798572253403688698282869688059193488838121382560201386508420787017279976665365363637936941041226248200650752 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P03LogY) * q11EdgeS003G001082P03LogP6) / ((1 : Rat) - (q11EdgeS003G001082P03LogY ^ 2))))) = N3.frac (-5133798887430824901900856341924618688157557944126221691572589371181955963683317442924181635126500453925911857691941521886233089105596636330345235261663976173) (21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (863121882518 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5133798887430824901900856341924618688157557944126221691572589371181955963683317442924181635126500453925911857691941521886233089105596636330345235261663976173 : Int) * 863121882518 + (1 : Int) * 21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360) * (21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360 : Int) = (-5133798887406253277073136645699509751905624724724745136639656891063605565776130504385968996602417768323734087931343703550193868516530075241973236499175676653 : Int) * 21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360 * 863121882518 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P03LogY) * q11EdgeS003G001082P03LogP6) / ((1 : Rat) - (q11EdgeS003G001082P03LogY ^ 2))))) + ((q11EdgeS003G001082P03LogUp - q11EdgeS003G001082P03LogDown) / q11EdgeS003G001082P03LogDown)) = N3.frac (-5133798887406253277073136645699509751905624724724745136639656891063605565776130504385968996602417768323734087931343703550193868516530075241973236499175676653) (21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G001082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2022581775458092845444023452510171456014896900420562884706230438080364020618749202908143680194932086587711633995623626586589345455177930045820946087936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5133798887406253277073136645699509751905624724724745136639656891063605565776130504385968996602417768323734087931343703550193868516530075241973236499175676653 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360) * (2022581775458092845444023452510171456014896900420562884706230438080364020618749202908143680194932086587711633995623626586589345455177930045820946087936000000000000000000000 : Int) = (2314296495769978343545153355353932452885817599233872034252442047202288477654340570297577590369079109694869675948689912141585910855186720310933744923502755458661934015134371 : Int) * 21208307077827451635043123357393055446622765322553921473937202878405557832843255641886096676040811076257963143285950398716595095000086531757267443651035791360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P03LogY) * q11EdgeS003G001082P03LogP6) / ((1 : Rat) - (q11EdgeS003G001082P03LogY ^ 2))))) + ((q11EdgeS003G001082P03LogUp - q11EdgeS003G001082P03LogDown) / q11EdgeS003G001082P03LogDown)) + ((q11EdgeS003G001082P03LogK : Rat) * L2.hi)) = N3.frac (2314296495769978343545153355353932452885817599233872034252442047202288477654340570297577590369079109694869675948689912141585910855186720310933744923502755458661934015134371) (2022581775458092845444023452510171456014896900420562884706230438080364020618749202908143680194932086587711633995623626586589345455177930045820946087936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2022581775458092845444023452510171456014896900420562884706230438080364020618749202908143680194932086587711633995623626586589345455177930045820946087936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1258092967158 : Int) * 2022581775458092845444023452510171456014896900420562884706230438080364020618749202908143680194932086587711633995623626586589345455177930045820946087936000000000000000000000 ≤ (2314296495758418319258846734729000873025891042312329784932205611891974445229115063940513402570690426552608027123138808679112822794781349960878931795292644663305704720614749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1863473254910055824125309861723822826083795129148079123447560987469985447882326955416265157603518965415678366237971207670395587309275256148143120025326854469929976383668224 rfl
  have hInt115 : (2314296495758418319258846734729000873025891042312329784932205611891974445229115063940513402570690426552608027123138808679112822794781349960878931795292644663305704720614749 : Int) * 1099511627776 < ((1258092967158 : Int)+1) * 2022581775458092845444023452510171456014896900420562884706230438080364020618749202908143680194932086587711633995623626586589345455177930045820946087936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159108520548037021318713590786348629931101771272483761258669450610378572736422247491878522591413121172033267757652418916193758145902673897677826062609145530070023616331775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P03LogY) * q11EdgeS003G001082P03LogP6) / ((1 : Rat) - (q11EdgeS003G001082P03LogY ^ 2))))) + ((q11EdgeS003G001082P03LogK : Rat) * L2.lo))) = N3.frac (1258092967158) 1099511627776 := root129_rdn_cert (1258092967158 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2022581775458092845444023452510171456014896900420562884706230438080364020618749202908143680194932086587711633995623626586589345455177930045820946087936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1258092967166 : Int)-1) * 2022581775458092845444023452510171456014896900420562884706230438080364020618749202908143680194932086587711633995623626586589345455177930045820946087936000000000000000000000 < (2314296495769978343545153355353932452885817599233872034252442047202288477654340570297577590369079109694869675948689912141585910855186720310933744923502755458661934015134371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415781946870491016381361434567809306595554896653731415731053394501578802080563537780958107924190437581069356565380605453969537123924259249190003353212547868695677575888895 rfl
  have hInt119 : (2314296495769978343545153355353932452885817599233872034252442047202288477654340570297577590369079109694869675948689912141585910855186720310933744923502755458661934015134371 : Int) * 1099511627776 ≤ (1258092967166 : Int) * 2022581775458092845444023452510171456014896900420562884706230438080364020618749202908143680194932086587711633995623626586589345455177930045820946087936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1606799828587601829062662017942362149419342003766831468975177043578785218538185665127185572270741649006642277430243021132619808331253670796630942734723452131304322424111104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P03LogY) * q11EdgeS003G001082P03LogP6) / ((1 : Rat) - (q11EdgeS003G001082P03LogY ^ 2))))) + ((q11EdgeS003G001082P03LogUp - q11EdgeS003G001082P03LogDown) / q11EdgeS003G001082P03LogDown)) + ((q11EdgeS003G001082P03LogK : Rat) * L2.hi))) = N3.frac (1258092967166) 1099511627776 := root129_rup_cert (1258092967166 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G001082P03LogPositive.lo = N3.frac (629046483579) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G001082P03LogPositive.hi = N3.frac (629046483583) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1258092967158 : Int) * 549755813888 = (629046483579 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082P03LogY) * q11EdgeS003G001082P03LogP6) / ((1 : Rat) - (q11EdgeS003G001082P03LogY ^ 2))))) + ((q11EdgeS003G001082P03LogK : Rat) * L2.lo))) = q11EdgeS003G001082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1258092967166 : Int) * 549755813888 = (629046483583 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G001082P03LogY * q11EdgeS003G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082P03LogY) * q11EdgeS003G001082P03LogP6) / ((1 : Rat) - (q11EdgeS003G001082P03LogY ^ 2))))) + ((q11EdgeS003G001082P03LogUp - q11EdgeS003G001082P03LogDown) / q11EdgeS003G001082P03LogDown)) + ((q11EdgeS003G001082P03LogK : Rat) * L2.hi))) = q11EdgeS003G001082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G001082P03LogValue : QI := ⟨((629046483579 : Rat) / 549755813888), ((629046483583 : Rat) / 549755813888)⟩
theorem q11EdgeS003G001082P03LogValue_exact : logI q11EdgeS003G001082P03LogArgument = q11EdgeS003G001082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082P03LogArgument q11EdgeS003G001082P03LogK q11EdgeS003G001082P03LogPositive q11EdgeS003G001082P03LogValue q11EdgeS003G001082P03LogK_exact q11EdgeS003G001082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P03LogArgument = N3.frac (4992364729463875018278029951515126218448081) (1589915393561538801759629795451978001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1589915393561538801759629795451978001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1589915393561538801759629795451978001562499 rfl
  have hInt7 : (0 : Int) * 1589915393561538801759629795451978001562500 < (4992364729463875018278029951515126218448081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4992364729463875018278029951515126218448080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P03LogPositive.lo = N3.frac (629046483579) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G001082P03LogPositive.hi = N3.frac (629046483583) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G001082P03LogValue.lo = N3.frac (629046483579) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G001082P03LogValue.hi = N3.frac (629046483583) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (629046483579 : Int) * 549755813888 = (629046483579 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G001082P03LogPositive.lo = q11EdgeS003G001082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (629046483583 : Int) * 549755813888 = (629046483583 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G001082P03LogPositive.hi = q11EdgeS003G001082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082P03AtanMagnitude : Rat := ((2218286000342458104759 : Rat) / 267529344462500000000)
def q11EdgeS003G001082P03AtanReduced : Rat := ((267529344462500000000 : Rat) / 2218286000342458104759)
def q11EdgeS003G001082P03AtanRatio : Rat := ((267529344462500000000 : Rat) / 2218286000342458104759)
def q11EdgeS003G001082P03AtanDown : Rat := ((132603111123 : Rat) / 1099511627776)
def q11EdgeS003G001082P03AtanUp : Rat := ((33150777781 : Rat) / 274877906944)
def q11EdgeS003G001082P03AtanIndex : Nat := 0
theorem q11EdgeS003G001082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082P03AtanArgument = q11EdgeS003G001082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082P03AtanArgument = N3.frac (2218286000342458104759) (267529344462500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (267529344462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267529344462499999999 rfl
  have hInt5 : (0 : Int) * 267529344462500000000 ≤ (2218286000342458104759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218286000342458104759 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082P03AtanMagnitude = N3.frac (2218286000342458104759) (267529344462500000000) := rfl
  have hInt8 : (267529344462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (267529344462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2218286000342458104759 : Int) * 267529344462500000000 = (2218286000342458104759 : Int) * 267529344462500000000 := rfl
  have hBridge11 : q11EdgeS003G001082P03AtanArgument = q11EdgeS003G001082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082P03AtanMagnitude = q11EdgeS003G001082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G001082P03AtanMagnitude = N3.frac (2218286000342458104759) (267529344462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (267529344462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267529344462499999999 rfl
  have hInt5 : (1 : Int) * 267529344462500000000 < (2218286000342458104759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1950756655879958104758 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (267529344462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2218286000342458104759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2218286000342458104759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 267529344462500000000 * (2218286000342458104759 : Int) = (267529344462500000000 : Int) * 1 * (2218286000342458104759 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082P03AtanMagnitude) = N3.frac (267529344462500000000) (2218286000342458104759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082P03AtanReduced = N3.frac (267529344462500000000) (2218286000342458104759) := rfl
  have hInt14 : (2218286000342458104759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2218286000342458104759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (267529344462500000000 : Int) * 2218286000342458104759 = (267529344462500000000 : Int) * 2218286000342458104759 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082P03AtanMagnitude) = q11EdgeS003G001082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082P03AtanIndex_exact : atIdx q11EdgeS003G001082P03AtanReduced = q11EdgeS003G001082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G001082P03AtanReduced = N3.frac (267529344462500000000) (2218286000342458104759) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2218286000342458104759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2218286000342458104758 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (267529344462500000000 : Int) * 8 < (1 : Int) * 2218286000342458104759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78051244642458104758 rfl
  have hBridge13 : q11EdgeS003G001082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G001082P03AtanIndex]
theorem q11EdgeS003G001082P03AtanRatio_exact : (q11EdgeS003G001082P03AtanReduced - (q11EdgeS003G001082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082P03AtanReduced * ((q11EdgeS003G001082P03AtanIndex : Rat) / 4)) = q11EdgeS003G001082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G001082P03AtanReduced = N3.frac (267529344462500000000) (2218286000342458104759) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G001082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G001082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G001082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2218286000342458104759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2218286000342458104759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((267529344462500000000 : Int) * 1 - (0 : Int) * 2218286000342458104759) * (2218286000342458104759 : Int) = (267529344462500000000 : Int) * 2218286000342458104759 * 1 := rfl
  have hBridge16 : (q11EdgeS003G001082P03AtanReduced - ((q11EdgeS003G001082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (267529344462500000000) (2218286000342458104759) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2218286000342458104759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (267529344462500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2218286000342458104759 * 1 := rfl
  have hBridge22 : (q11EdgeS003G001082P03AtanReduced * ((q11EdgeS003G001082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082P03AtanReduced * ((q11EdgeS003G001082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2218286000342458104759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2218286000342458104759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (267529344462500000000 : Int) * 1 * (2218286000342458104759 : Int) = (267529344462500000000 : Int) * 2218286000342458104759 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082P03AtanReduced - ((q11EdgeS003G001082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P03AtanReduced * ((q11EdgeS003G001082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (267529344462500000000) (2218286000342458104759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082P03AtanRatio = N3.frac (267529344462500000000) (2218286000342458104759) := rfl
  have hInt35 : (2218286000342458104759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2218286000342458104759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (267529344462500000000 : Int) * 2218286000342458104759 = (267529344462500000000 : Int) * 2218286000342458104759 := rfl
  have hBridge38 : ((q11EdgeS003G001082P03AtanReduced - ((q11EdgeS003G001082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P03AtanReduced * ((q11EdgeS003G001082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082P03AtanDown_exact : rdn q11EdgeS003G001082P03AtanRatio = q11EdgeS003G001082P03AtanDown := by
  have hBridge1 : q11EdgeS003G001082P03AtanRatio = N3.frac (267529344462500000000) (2218286000342458104759) := rfl
  have hInt2 : 0 < (2218286000342458104759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (132603111123 : Int) * 2218286000342458104759 ≤ (267529344462500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1803398670070347865643 rfl
  have hInt4 : (267529344462500000000 : Int) * 1099511627776 < ((132603111123 : Int)+1) * 2218286000342458104759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 414887330272110239115 rfl
  have hBridge5 : (rdn q11EdgeS003G001082P03AtanRatio) = N3.frac (132603111123) 1099511627776 := root129_rdn_cert (132603111123 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132603111123 : Int) * 1099511627776 = (132603111123 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082P03AtanRatio) = q11EdgeS003G001082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082P03AtanUp_exact : rup q11EdgeS003G001082P03AtanRatio = q11EdgeS003G001082P03AtanUp := by
  have hBridge1 : q11EdgeS003G001082P03AtanRatio = N3.frac (267529344462500000000) (2218286000342458104759) := rfl
  have hInt2 : 0 < (2218286000342458104759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((132603111124 : Int)-1) * 2218286000342458104759 < (267529344462500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1803398670070347865642 rfl
  have hInt4 : (267529344462500000000 : Int) * 1099511627776 ≤ (132603111124 : Int) * 2218286000342458104759 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 414887330272110239116 rfl
  have hBridge5 : (rup q11EdgeS003G001082P03AtanRatio) = N3.frac (132603111124) 1099511627776 := root129_rup_cert (132603111124 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P03AtanUp = N3.frac (33150777781) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132603111124 : Int) * 274877906944 = (33150777781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082P03AtanRatio) = q11EdgeS003G001082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082P03AtanH0 : Rat := ((141341121610516780798630113454749511047482509690722156448446245200261727974098241834749265808062984866858844163659041688531 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G001082P03AtanH1 : Rat := ((116464591465892357722893765235352900159764831767883204804774781944900675497938705665605394809980143 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G001082P03AtanH2 : Rat := ((19235658431240805584975023658215944062797620109688989125250323494543212451 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G001082P03AtanH3 : Rat := ((15896814704522142152344452037143546793411420744311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G001082P03AtanH4 : Rat := ((13139931750045432744877775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G001082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P03AtanP1 : Rat := ((17583585079498686321129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G001082P03AtanP2 : Rat := ((309182464247968822951859261715263176111834641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G001082P03AtanP3 : Rat := ((5436536165193220616966923391533008563533555416406176490399072429689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G001082P03AtanP4 : Rat := ((95593796198446519412359736992822394978129020243857078355374764574509979029466618927598881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G001082P03AtanP5 : Rat := ((1680881648527642460267611199957960554608146581326900389899023822691799586028878998354010311328811044171267056649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G001082P03AtanP6 : Rat := ((29555925475453808968965917460528390217418323467699778843962847768112448718482277544107348084134478387640598068900958427357881848636721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G001082P03AtanH6_exact : hsum (-q11EdgeS003G001082P03AtanDown ^ 2) 6 0 = q11EdgeS003G001082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132603111123 : Int) * (132603111123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03AtanDown ^ 2) = (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) := pow_two q11EdgeS003G001082P03AtanDown
  have hBridge8 : (q11EdgeS003G001082P03AtanDown ^ 2) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P03AtanDown ^ 2)) = N3.frac (-17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082P03AtanH5_exact : hsum (-q11EdgeS003G001082P03AtanDown ^ 2) 5 1 = q11EdgeS003G001082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132603111123 : Int) * (132603111123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03AtanDown ^ 2) = (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) := pow_two q11EdgeS003G001082P03AtanDown
  have hBridge8 : (q11EdgeS003G001082P03AtanDown ^ 2) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P03AtanDown ^ 2)) = N3.frac (-17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17583585079498686321129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH6)) = q11EdgeS003G001082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P03AtanDown ^ 2) 5 0 q11EdgeS003G001082P03AtanH6 q11EdgeS003G001082P03AtanH5 q11EdgeS003G001082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0cd7a1d6e6035885 : q11EdgeS003G001082P03AtanH4 = N3.frac (13139931750045432744877775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanH4_exact : hsum (-q11EdgeS003G001082P03AtanDown ^ 2) 4 2 = q11EdgeS003G001082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132603111123 : Int) * (132603111123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03AtanDown ^ 2) = (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) := pow_two q11EdgeS003G001082P03AtanDown
  have hBridge8 : (q11EdgeS003G001082P03AtanDown ^ 2) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P03AtanDown ^ 2)) = N3.frac (-17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P03AtanH4 = N3.frac (13139931750045432744877775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cd7a1d6e6035885
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17583585079498686321129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17583585079498686321129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH5) = N3.frac (-17583585079498686321129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17583585079498686321129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13139931750045432744877775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH5)) = N3.frac (13139931750045432744877775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13139931750045432744877775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13139931750045432744877775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH5)) = q11EdgeS003G001082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P03AtanDown ^ 2) 4 1 q11EdgeS003G001082P03AtanH5 q11EdgeS003G001082P03AtanH4 q11EdgeS003G001082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4481faafcac3bd01 : q11EdgeS003G001082P03AtanH3 = N3.frac (15896814704522142152344452037143546793411420744311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanH3_exact : hsum (-q11EdgeS003G001082P03AtanDown ^ 2) 3 3 = q11EdgeS003G001082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132603111123 : Int) * (132603111123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03AtanDown ^ 2) = (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) := pow_two q11EdgeS003G001082P03AtanDown
  have hBridge8 : (q11EdgeS003G001082P03AtanDown ^ 2) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P03AtanDown ^ 2)) = N3.frac (-17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P03AtanH3 = N3.frac (15896814704522142152344452037143546793411420744311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4481faafcac3bd01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P03AtanH4 = N3.frac (13139931750045432744877775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cd7a1d6e6035885
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17583585079498686321129 : Int) * (13139931750045432744877775 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-25671900873969992556583017533652346114833889775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH4) = N3.frac (-25671900873969992556583017533652346114833889775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-25671900873969992556583017533652346114833889775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15896814704522142152344452037143546793411420744311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH4)) = N3.frac (15896814704522142152344452037143546793411420744311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15896814704522142152344452037143546793411420744311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15896814704522142152344452037143546793411420744311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH4)) = q11EdgeS003G001082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P03AtanDown ^ 2) 3 2 q11EdgeS003G001082P03AtanH4 q11EdgeS003G001082P03AtanH3 q11EdgeS003G001082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d28abb9fbe7b2915 : q11EdgeS003G001082P03AtanH2 = N3.frac (19235658431240805584975023658215944062797620109688989125250323494543212451) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanH2_exact : hsum (-q11EdgeS003G001082P03AtanDown ^ 2) 2 4 = q11EdgeS003G001082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132603111123 : Int) * (132603111123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03AtanDown ^ 2) = (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) := pow_two q11EdgeS003G001082P03AtanDown
  have hBridge8 : (q11EdgeS003G001082P03AtanDown ^ 2) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P03AtanDown ^ 2)) = N3.frac (-17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P03AtanH2 = N3.frac (19235658431240805584975023658215944062797620109688989125250323494543212451) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d28abb9fbe7b2915
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P03AtanH3 = N3.frac (15896814704522142152344452037143546793411420744311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4481faafcac3bd01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17583585079498686321129 : Int) * (15896814704522142152344452037143546793411420744311 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-39931856264284408088249769991231922260940551188563882817468943935121017 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH3) = N3.frac (-39931856264284408088249769991231922260940551188563882817468943935121017) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-39931856264284408088249769991231922260940551188563882817468943935121017 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19235658431240805584975023658215944062797620109688989125250323494543212451 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH3)) = N3.frac (19235658431240805584975023658215944062797620109688989125250323494543212451) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19235658431240805584975023658215944062797620109688989125250323494543212451 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19235658431240805584975023658215944062797620109688989125250323494543212451 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH3)) = q11EdgeS003G001082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P03AtanDown ^ 2) 2 3 q11EdgeS003G001082P03AtanH3 q11EdgeS003G001082P03AtanH2 q11EdgeS003G001082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cc453fa51aba76a9 : q11EdgeS003G001082P03AtanH1 = N3.frac (116464591465892357722893765235352900159764831767883204804774781944900675497938705665605394809980143) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanH1_exact : hsum (-q11EdgeS003G001082P03AtanDown ^ 2) 1 5 = q11EdgeS003G001082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132603111123 : Int) * (132603111123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03AtanDown ^ 2) = (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) := pow_two q11EdgeS003G001082P03AtanDown
  have hBridge8 : (q11EdgeS003G001082P03AtanDown ^ 2) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P03AtanDown ^ 2)) = N3.frac (-17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P03AtanH1 = N3.frac (116464591465892357722893765235352900159764831767883204804774781944900675497938705665605394809980143) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc453fa51aba76a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P03AtanH2 = N3.frac (19235658431240805584975023658215944062797620109688989125250323494543212451) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d28abb9fbe7b2915
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-17583585079498686321129 : Int) * (19235658431240805584975023658215944062797620109688989125250323494543212451 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-338231836585898936277476201324155381127972320577565847437502161773803139998841528552506657177179 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH2) = N3.frac (-338231836585898936277476201324155381127972320577565847437502161773803139998841528552506657177179) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-338231836585898936277476201324155381127972320577565847437502161773803139998841528552506657177179 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116464591465892357722893765235352900159764831767883204804774781944900675497938705665605394809980143 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH2)) = N3.frac (116464591465892357722893765235352900159764831767883204804774781944900675497938705665605394809980143) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116464591465892357722893765235352900159764831767883204804774781944900675497938705665605394809980143 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116464591465892357722893765235352900159764831767883204804774781944900675497938705665605394809980143 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH2)) = q11EdgeS003G001082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P03AtanDown ^ 2) 1 4 q11EdgeS003G001082P03AtanH2 q11EdgeS003G001082P03AtanH1 q11EdgeS003G001082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c030ee5616396f70 : q11EdgeS003G001082P03AtanH0 = N3.frac (141341121610516780798630113454749511047482509690722156448446245200261727974098241834749265808062984866858844163659041688531) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanH0_exact : hsum (-q11EdgeS003G001082P03AtanDown ^ 2) 0 6 = q11EdgeS003G001082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132603111123 : Int) * (132603111123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P03AtanDown ^ 2) = (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) := pow_two q11EdgeS003G001082P03AtanDown
  have hBridge8 : (q11EdgeS003G001082P03AtanDown ^ 2) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P03AtanDown ^ 2)) = N3.frac (-17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P03AtanH0 = N3.frac (141341121610516780798630113454749511047482509690722156448446245200261727974098241834749265808062984866858844163659041688531) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c030ee5616396f70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P03AtanH1 = N3.frac (116464591465892357722893765235352900159764831767883204804774781944900675497938705665605394809980143) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc453fa51aba76a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-17583585079498686321129 : Int) * (116464591465892357722893765235352900159764831767883204804774781944900675497938705665605394809980143 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-682621684263191632445441005416142040651308914885136757240019409473891236828023869881228622344595862115830294842070447149 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH1) = N3.frac (-682621684263191632445441005416142040651308914885136757240019409473891236828023869881228622344595862115830294842070447149) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-682621684263191632445441005416142040651308914885136757240019409473891236828023869881228622344595862115830294842070447149 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141341121610516780798630113454749511047482509690722156448446245200261727974098241834749265808062984866858844163659041688531 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH1)) = N3.frac (141341121610516780798630113454749511047482509690722156448446245200261727974098241834749265808062984866858844163659041688531) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141341121610516780798630113454749511047482509690722156448446245200261727974098241834749265808062984866858844163659041688531 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141341121610516780798630113454749511047482509690722156448446245200261727974098241834749265808062984866858844163659041688531 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P03AtanDown ^ 2)) * q11EdgeS003G001082P03AtanH1)) = q11EdgeS003G001082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P03AtanDown ^ 2) 0 5 q11EdgeS003G001082P03AtanH1 q11EdgeS003G001082P03AtanH0 q11EdgeS003G001082P03AtanH1_exact hBridge33
theorem q11EdgeS003G001082P03AtanP0_exact : (q11EdgeS003G001082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G001082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6630f19e37560610 : q11EdgeS003G001082P03AtanP1 = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanP1_exact : (q11EdgeS003G001082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G001082P03AtanP1 = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6630f19e37560610
  have hBridge2 : q11EdgeS003G001082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132603111123 : Int) * (132603111123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P03AtanDown ^ 2) = (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) := pow_two q11EdgeS003G001082P03AtanDown
  have hBridge10 : (q11EdgeS003G001082P03AtanDown ^ 2) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17583585079498686321129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P03AtanP0 * (q11EdgeS003G001082P03AtanDown ^ 2)) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17583585079498686321129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17583585079498686321129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P03AtanP0 * (q11EdgeS003G001082P03AtanDown ^ 2)) = q11EdgeS003G001082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P03AtanDown ^ 2) 0 q11EdgeS003G001082P03AtanP0 q11EdgeS003G001082P03AtanP1 q11EdgeS003G001082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3c0d7db16b4dfc8d : q11EdgeS003G001082P03AtanP2 = N3.frac (309182464247968822951859261715263176111834641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanP2_exact : (q11EdgeS003G001082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G001082P03AtanP2 = N3.frac (309182464247968822951859261715263176111834641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c0d7db16b4dfc8d
  have hBridge2 : q11EdgeS003G001082P03AtanP1 = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6630f19e37560610
  have hBridge3 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132603111123 : Int) * (132603111123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P03AtanDown ^ 2) = (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) := pow_two q11EdgeS003G001082P03AtanDown
  have hBridge10 : (q11EdgeS003G001082P03AtanDown ^ 2) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17583585079498686321129 : Int) * (17583585079498686321129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (309182464247968822951859261715263176111834641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P03AtanP1 * (q11EdgeS003G001082P03AtanDown ^ 2)) = N3.frac (309182464247968822951859261715263176111834641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (309182464247968822951859261715263176111834641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (309182464247968822951859261715263176111834641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P03AtanP1 * (q11EdgeS003G001082P03AtanDown ^ 2)) = q11EdgeS003G001082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P03AtanDown ^ 2) 1 q11EdgeS003G001082P03AtanP1 q11EdgeS003G001082P03AtanP2 q11EdgeS003G001082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c78baa4b73892012 : q11EdgeS003G001082P03AtanP3 = N3.frac (5436536165193220616966923391533008563533555416406176490399072429689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanP3_exact : (q11EdgeS003G001082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G001082P03AtanP3 = N3.frac (5436536165193220616966923391533008563533555416406176490399072429689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c78baa4b73892012
  have hBridge2 : q11EdgeS003G001082P03AtanP2 = N3.frac (309182464247968822951859261715263176111834641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c0d7db16b4dfc8d
  have hBridge3 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132603111123 : Int) * (132603111123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P03AtanDown ^ 2) = (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) := pow_two q11EdgeS003G001082P03AtanDown
  have hBridge10 : (q11EdgeS003G001082P03AtanDown ^ 2) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (309182464247968822951859261715263176111834641 : Int) * (17583585079498686321129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5436536165193220616966923391533008563533555416406176490399072429689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P03AtanP2 * (q11EdgeS003G001082P03AtanDown ^ 2)) = N3.frac (5436536165193220616966923391533008563533555416406176490399072429689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5436536165193220616966923391533008563533555416406176490399072429689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5436536165193220616966923391533008563533555416406176490399072429689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P03AtanP2 * (q11EdgeS003G001082P03AtanDown ^ 2)) = q11EdgeS003G001082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P03AtanDown ^ 2) 2 q11EdgeS003G001082P03AtanP2 q11EdgeS003G001082P03AtanP3 q11EdgeS003G001082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ee0294ff87bbf01e : q11EdgeS003G001082P03AtanP4 = N3.frac (95593796198446519412359736992822394978129020243857078355374764574509979029466618927598881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanP4_exact : (q11EdgeS003G001082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G001082P03AtanP4 = N3.frac (95593796198446519412359736992822394978129020243857078355374764574509979029466618927598881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee0294ff87bbf01e
  have hBridge2 : q11EdgeS003G001082P03AtanP3 = N3.frac (5436536165193220616966923391533008563533555416406176490399072429689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c78baa4b73892012
  have hBridge3 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132603111123 : Int) * (132603111123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P03AtanDown ^ 2) = (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) := pow_two q11EdgeS003G001082P03AtanDown
  have hBridge10 : (q11EdgeS003G001082P03AtanDown ^ 2) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5436536165193220616966923391533008563533555416406176490399072429689 : Int) * (17583585079498686321129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (95593796198446519412359736992822394978129020243857078355374764574509979029466618927598881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P03AtanP3 * (q11EdgeS003G001082P03AtanDown ^ 2)) = N3.frac (95593796198446519412359736992822394978129020243857078355374764574509979029466618927598881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95593796198446519412359736992822394978129020243857078355374764574509979029466618927598881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (95593796198446519412359736992822394978129020243857078355374764574509979029466618927598881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P03AtanP3 * (q11EdgeS003G001082P03AtanDown ^ 2)) = q11EdgeS003G001082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P03AtanDown ^ 2) 3 q11EdgeS003G001082P03AtanP3 q11EdgeS003G001082P03AtanP4 q11EdgeS003G001082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_da23ae648e7fb378 : q11EdgeS003G001082P03AtanP5 = N3.frac (1680881648527642460267611199957960554608146581326900389899023822691799586028878998354010311328811044171267056649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanP5_exact : (q11EdgeS003G001082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G001082P03AtanP5 = N3.frac (1680881648527642460267611199957960554608146581326900389899023822691799586028878998354010311328811044171267056649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da23ae648e7fb378
  have hBridge2 : q11EdgeS003G001082P03AtanP4 = N3.frac (95593796198446519412359736992822394978129020243857078355374764574509979029466618927598881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee0294ff87bbf01e
  have hBridge3 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132603111123 : Int) * (132603111123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P03AtanDown ^ 2) = (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) := pow_two q11EdgeS003G001082P03AtanDown
  have hBridge10 : (q11EdgeS003G001082P03AtanDown ^ 2) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95593796198446519412359736992822394978129020243857078355374764574509979029466618927598881 : Int) * (17583585079498686321129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1680881648527642460267611199957960554608146581326900389899023822691799586028878998354010311328811044171267056649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P03AtanP4 * (q11EdgeS003G001082P03AtanDown ^ 2)) = N3.frac (1680881648527642460267611199957960554608146581326900389899023822691799586028878998354010311328811044171267056649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1680881648527642460267611199957960554608146581326900389899023822691799586028878998354010311328811044171267056649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1680881648527642460267611199957960554608146581326900389899023822691799586028878998354010311328811044171267056649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P03AtanP4 * (q11EdgeS003G001082P03AtanDown ^ 2)) = q11EdgeS003G001082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P03AtanDown ^ 2) 4 q11EdgeS003G001082P03AtanP4 q11EdgeS003G001082P03AtanP5 q11EdgeS003G001082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_33fe6746d249d0ea : q11EdgeS003G001082P03AtanP6 = N3.frac (29555925475453808968965917460528390217418323467699778843962847768112448718482277544107348084134478387640598068900958427357881848636721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanP6_exact : (q11EdgeS003G001082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G001082P03AtanP6 = N3.frac (29555925475453808968965917460528390217418323467699778843962847768112448718482277544107348084134478387640598068900958427357881848636721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_33fe6746d249d0ea
  have hBridge2 : q11EdgeS003G001082P03AtanP5 = N3.frac (1680881648527642460267611199957960554608146581326900389899023822691799586028878998354010311328811044171267056649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da23ae648e7fb378
  have hBridge3 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132603111123 : Int) * (132603111123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17583585079498686321129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P03AtanDown ^ 2) = (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanDown) := pow_two q11EdgeS003G001082P03AtanDown
  have hBridge10 : (q11EdgeS003G001082P03AtanDown ^ 2) = N3.frac (17583585079498686321129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1680881648527642460267611199957960554608146581326900389899023822691799586028878998354010311328811044171267056649 : Int) * (17583585079498686321129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (29555925475453808968965917460528390217418323467699778843962847768112448718482277544107348084134478387640598068900958427357881848636721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P03AtanP5 * (q11EdgeS003G001082P03AtanDown ^ 2)) = N3.frac (29555925475453808968965917460528390217418323467699778843962847768112448718482277544107348084134478387640598068900958427357881848636721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29555925475453808968965917460528390217418323467699778843962847768112448718482277544107348084134478387640598068900958427357881848636721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (29555925475453808968965917460528390217418323467699778843962847768112448718482277544107348084134478387640598068900958427357881848636721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P03AtanP5 * (q11EdgeS003G001082P03AtanDown ^ 2)) = q11EdgeS003G001082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P03AtanDown ^ 2) 5 q11EdgeS003G001082P03AtanP5 q11EdgeS003G001082P03AtanP6 q11EdgeS003G001082P03AtanP5_exact hBridge19
def q11EdgeS003G001082P03AtanSeries : QI := ⟨((294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579 : Rat) / (715 * 2 ^ 520)), ((294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G001082P03AtanShifted : QI := ⟨((294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579 : Rat) / (715 * 2 ^ 520)), ((294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G001082P03AtanPositive : QI := ⟨((67909992256263374754898108370857162260598933337282115400505335818553008668909904069252912804985002694411711087023098051245375677180444607071512542106878499586136055577156239 : Rat) / (13637542724609375 * 2 ^ 520)), ((67909992256314170559293114133859052463351776273174999981810660043867106911540965326798798095930989297579474184978075860451013699070573177526284756108225835817081186413077873 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS003G001082P03AtanValue : QI := ⟨((797571528747 : Rat) / 549755813888), ((199392882187 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f7760a02677cca9b : q11EdgeS003G001082P03AtanSeries.lo = N3.frac (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3bce2297ad9fe421 : q11EdgeS003G001082P03AtanSeries.hi = N3.frac (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanSeries_exact : atser q11EdgeS003G001082P03AtanRatio = q11EdgeS003G001082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082P03AtanRatio q11EdgeS003G001082P03AtanDown q11EdgeS003G001082P03AtanUp q11EdgeS003G001082P03AtanH0 q11EdgeS003G001082P03AtanP6 q11EdgeS003G001082P03AtanSeries
    q11EdgeS003G001082P03AtanDown_exact q11EdgeS003G001082P03AtanUp_exact q11EdgeS003G001082P03AtanH0_exact q11EdgeS003G001082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P03AtanDown = N3.frac (132603111123) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082P03AtanUp = N3.frac (33150777781) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G001082P03AtanH0 = N3.frac (141341121610516780798630113454749511047482509690722156448446245200261727974098241834749265808062984866858844163659041688531) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c030ee5616396f70
  have hBridge7 : q11EdgeS003G001082P03AtanP6 = N3.frac (29555925475453808968965917460528390217418323467699778843962847768112448718482277544107348084134478387640598068900958427357881848636721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_33fe6746d249d0ea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (132603111123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132603111123 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G001082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (132603111123 : Int) * (141341121610516780798630113454749511047482509690722156448446245200261727974098241834749265808062984866858844163659041688531 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (18742272455168813409696981620614246845559239361917754473651508472982411303233346827732184296789240371683150672589019903307965747630313 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanH0) = N3.frac (18742272455168813409696981620614246845559239361917754473651508472982411303233346827732184296789240371683150672589019903307965747630313) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (132603111123 : Int) * (29555925475453808968965917460528390217418323467699778843962847768112448718482277544107348084134478387640598068900958427357881848636721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3919207670164708039565401611418092094296628076963752475248529980278547573376544393087394211841325390911948095516653000824140530064679780821347683 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanP6) = N3.frac (3919207670164708039565401611418092094296628076963752475248529980278547573376544393087394211841325390911948095516653000824140530064679780821347683) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3919207670164708039565401611418092094296628076963752475248529980278547573376544393087394211841325390911948095516653000824140530064679780821347683 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3919207670164708039565401611418092094296628076963752475248529980278547573376544393087394211841325390911948095516653000824140530064679780821347683 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanP6) / (13 : Rat)) = N3.frac (3919207670164708039565401611418092094296628076963752475248529980278547573376544393087394211841325390911948095516653000824140530064679780821347683) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((18742272455168813409696981620614246845559239361917754473651508472982411303233346827732184296789240371683150672589019903307965747630313 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3919207670164708039565401611418092094296628076963752475248529980278547573376544393087394211841325390911948095516653000824140530064679780821347683 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanH0) - ((q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanP6) / (13 : Rat))) = N3.frac (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((18742272455168813409696981620614246845559239361917754473651508472982411303233346827732184296789240371683150672589019903307965747630313 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3919207670164708039565401611418092094296628076963752475248529980278547573376544393087394211841325390911948095516653000824140530064679780821347683 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (294554222161188954237451574088278558517801695382373152221748528551172008391796934722557322587069776549710478572339804178654405425935794081142399220495770992709 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanH0) + ((q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanP6) / (13 : Rat))) = N3.frac (294554222161188954237451574088278558517801695382373152221748528551172008391796934722557322587069776549710478572339804178654405425935794081142399220495770992709) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33150777781 : Int) * 1099511627776 - (132603111123 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G001082P03AtanUp - q11EdgeS003G001082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((294554222161188954237451574088278558517801695382373152221748528551172008391796934722557322587069776549710478572339804178654405425935794081142399220495770992709 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanH0) + ((q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P03AtanUp - q11EdgeS003G001082P03AtanDown)) = N3.frac (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G001082P03AtanSeries.lo = N3.frac (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7760a02677cca9b
  have hBridge52 : q11EdgeS003G001082P03AtanSeries.hi = N3.frac (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bce2297ad9fe421
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanH0) - ((q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanP6) / (13 : Rat))) = q11EdgeS003G001082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanH0) + ((q11EdgeS003G001082P03AtanDown * q11EdgeS003G001082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P03AtanUp - q11EdgeS003G001082P03AtanDown)) = q11EdgeS003G001082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fc39de80a5eaf3d7 : q11EdgeS003G001082P03AtanShifted.lo = N3.frac (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e35d4d302ee61fba : q11EdgeS003G001082P03AtanShifted.hi = N3.frac (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanShifted_exact : atanS q11EdgeS003G001082P03AtanReduced = q11EdgeS003G001082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082P03AtanReduced q11EdgeS003G001082P03AtanRatio q11EdgeS003G001082P03AtanIndex q11EdgeS003G001082P03AtanSeries q11EdgeS003G001082P03AtanShifted
    q11EdgeS003G001082P03AtanIndex_exact q11EdgeS003G001082P03AtanRatio_exact q11EdgeS003G001082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P03AtanSeries.lo = N3.frac (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7760a02677cca9b
  have hBridge5 : q11EdgeS003G001082P03AtanSeries.hi = N3.frac (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bce2297ad9fe421
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G001082P03AtanSeries.lo) = N3.frac (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G001082P03AtanSeries.hi) = N3.frac (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G001082P03AtanShifted.lo = N3.frac (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc39de80a5eaf3d7
  have hBridge17 : q11EdgeS003G001082P03AtanShifted.hi = N3.frac (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e35d4d302ee61fba
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G001082P03AtanSeries.lo) = q11EdgeS003G001082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G001082P03AtanSeries.hi) = q11EdgeS003G001082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G001082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c1cc656e24ba19c2 : q11EdgeS003G001082P03AtanPositive.lo = N3.frac (67909992256263374754898108370857162260598933337282115400505335818553008668909904069252912804985002694411711087023098051245375677180444607071512542106878499586136055577156239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3450186b2a4679d9 : q11EdgeS003G001082P03AtanPositive.hi = N3.frac (67909992256314170559293114133859052463351776273174999981810660043867106911540965326798798095930989297579474184978075860451013699070573177526284756108225835817081186413077873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P03AtanPositive_exact : atanP q11EdgeS003G001082P03AtanMagnitude = q11EdgeS003G001082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082P03AtanMagnitude q11EdgeS003G001082P03AtanReduced q11EdgeS003G001082P03AtanShifted q11EdgeS003G001082P03AtanPositive
    q11EdgeS003G001082P03AtanReduced_exact q11EdgeS003G001082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P03AtanMagnitude = N3.frac (2218286000342458104759) (267529344462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (267529344462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267529344462499999999 rfl
  have hInt7 : (1 : Int) * 267529344462500000000 < (2218286000342458104759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1950756655879958104758 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082P03AtanShifted.lo = N3.frac (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc39de80a5eaf3d7
  have hBridge24 : q11EdgeS003G001082P03AtanShifted.hi = N3.frac (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e35d4d302ee61fba
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (294554222163421004450927508533716400537103809290983399893753982924036305617929075515813455005455795413400875331719080434406211161306039383753090344489768468549 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (67909992256263374754898108370857162260598933337282115400505335818553008668909904069252912804985002694411711087023098051245375677180444607071512542106878499586136055577156239 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P03AtanShifted.hi) = N3.frac (67909992256263374754898108370857162260598933337282115400505335818553008668909904069252912804985002694411711087023098051245375677180444607071512542106878499586136055577156239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (294554222160757841393733456203926364340545705252000523133282515778894670093966294489485902703830163186407932779339489888147573595845138622835284444605422747579 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (67909992256314170559293114133859052463351776273174999981810660043867106911540965326798798095930989297579474184978075860451013699070573177526284756108225835817081186413077873 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P03AtanShifted.lo) = N3.frac (67909992256314170559293114133859052463351776273174999981810660043867106911540965326798798095930989297579474184978075860451013699070573177526284756108225835817081186413077873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082P03AtanPositive.lo = N3.frac (67909992256263374754898108370857162260598933337282115400505335818553008668909904069252912804985002694411711087023098051245375677180444607071512542106878499586136055577156239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1cc656e24ba19c2
  have hBridge46 : q11EdgeS003G001082P03AtanPositive.hi = N3.frac (67909992256314170559293114133859052463351776273174999981810660043867106911540965326798798095930989297579474184978075860451013699070573177526284756108225835817081186413077873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3450186b2a4679d9
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (67909992256263374754898108370857162260598933337282115400505335818553008668909904069252912804985002694411711087023098051245375677180444607071512542106878499586136055577156239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (67909992256263374754898108370857162260598933337282115400505335818553008668909904069252912804985002694411711087023098051245375677180444607071512542106878499586136055577156239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P03AtanShifted.hi) = q11EdgeS003G001082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (67909992256314170559293114133859052463351776273174999981810660043867106911540965326798798095930989297579474184978075860451013699070573177526284756108225835817081186413077873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (67909992256314170559293114133859052463351776273174999981810660043867106911540965326798798095930989297579474184978075860451013699070573177526284756108225835817081186413077873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P03AtanShifted.lo) = q11EdgeS003G001082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082P03AtanValue_exact : atanI q11EdgeS003G001082P03AtanArgument = q11EdgeS003G001082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082P03AtanArgument q11EdgeS003G001082P03AtanMagnitude q11EdgeS003G001082P03AtanPositive q11EdgeS003G001082P03AtanValue
    q11EdgeS003G001082P03AtanMagnitude_exact q11EdgeS003G001082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P03AtanArgument = N3.frac (2218286000342458104759) (267529344462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (267529344462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267529344462499999999 rfl
  have hInt7 : (0 : Int) * 267529344462500000000 ≤ (2218286000342458104759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218286000342458104759 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P03AtanPositive.lo = N3.frac (67909992256263374754898108370857162260598933337282115400505335818553008668909904069252912804985002694411711087023098051245375677180444607071512542106878499586136055577156239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1cc656e24ba19c2
  have hBridge10 : q11EdgeS003G001082P03AtanPositive.hi = N3.frac (67909992256314170559293114133859052463351776273174999981810660043867106911540965326798798095930989297579474184978075860451013699070573177526284756108225835817081186413077873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3450186b2a4679d9
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1595143057494 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (67909992256263374754898108370857162260598933337282115400505335818553008668909904069252912804985002694411711087023098051245375677180444607071512542106878499586136055577156239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21889016978133346262975396194046280997439546265106213392787445535714348607798014651423308960278932273336654844194197278272925256873531206577485966561457589843059503964094464 rfl
  have hInt13 : (67909992256263374754898108370857162260598933337282115400505335818553008668909904069252912804985002694411711087023098051245375677180444607071512542106878499586136055577156239 : Int) * 1099511627776 < ((1595143057494 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24920468714781482478213216470588386879258434993309613096823621028060364680788831483407453359981497173921024738829911737158881511732629914085111977966619210156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS003G001082P03AtanPositive.lo) = N3.frac (1595143057494) 1099511627776 := root129_rdn_cert (1595143057494 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1595143057496 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (67909992256314170559293114133859052463351776273174999981810660043867106911540965326798798095930989297579474184978075860451013699070573177526284756108225835817081186413077873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30930108859762598884895956523016625775989906973799644733726722608798795621857067775589631583294664667301163022819507227893103214917867689831715938481442258188546876477800447 rfl
  have hInt17 : (67909992256314170559293114133859052463351776273174999981810660043867106911540965326798798095930989297579474184978075860451013699070573177526284756108225835817081186413077873 : Int) * 1099511627776 ≤ (1595143057496 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15879376833152229856292656141618042100708074284616181755884343954975917666729778359241130736965764779956516560204601787538703553688293430830882006046634541811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS003G001082P03AtanPositive.hi) = N3.frac (1595143057496) 1099511627776 := root129_rup_cert (1595143057496 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082P03AtanValue.lo = N3.frac (797571528747) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G001082P03AtanValue.hi = N3.frac (199392882187) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1595143057494 : Int) * 549755813888 = (797571528747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082P03AtanPositive.lo) = q11EdgeS003G001082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1595143057496 : Int) * 137438953472 = (199392882187 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082P03AtanPositive.hi) = q11EdgeS003G001082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082P03 : EV := ⟨⟨((-244614810601 : Rat) / 549755813888), ((-244614810597 : Rat) / 549755813888)⟩, ⟨((629046483579 : Rat) / 1099511627776), ((629046483583 : Rat) / 1099511627776)⟩, ⟨((797571528747 : Rat) / 549755813888), ((199392882187 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G001082P03AtU_exact : edge q11EdgeS003G001082P03U q11EdgeS003G001082Y = q11EdgeS003G001082P03 := by
  refine q11Edge082_exact q11EdgeS003G001082P03U q11EdgeS003G001082Y q11EdgeS003G001082P03LogArgument q11EdgeS003G001082P03AtanArgument q11EdgeS003G001082P03LogValue q11EdgeS003G001082P03AtanValue q11EdgeS003G001082P03
    q11EdgeS003G001082P03LogArgument_exact q11EdgeS003G001082P03AtanArgument_exact q11EdgeS003G001082P03LogValue_exact q11EdgeS003G001082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P03U = N3.frac (2218286000342458104759) (1260918472210451361250) := rfl
  have hBridge5 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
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
  have hInt17 : 0 < (1260918472210451361250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260918472210451361249 rfl
  have hInt18 : (0 : Int) * 1260918472210451361250 ≤ (2218286000342458104759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218286000342458104759 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082P03LogValue.lo = N3.frac (629046483579) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G001082P03LogValue.hi = N3.frac (629046483583) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (629046483579 : Int) * (1099511627776 : Int) = (629046483579 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.lo) = N3.frac (629046483579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (629046483583 : Int) * (1099511627776 : Int) = (629046483583 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.hi) = N3.frac (629046483583) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082P03AtanValue.lo = N3.frac (797571528747) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G001082P03AtanValue.hi = N3.frac (199392882187) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((629046483579 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-470465144197 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.lo) - (1 : Rat)) = N3.frac (-470465144197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260918472210451361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2218286000342458104759 : Int) * (-470465144197 : Int) * (1386394521872940397047662510080000 : Int) = (-1043626243021300943636874266933523 : Int) * 1260918472210451361250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1043626243021300943636874266933523) (1386394521872940397047662510080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (797571528747 : Int) * (4332482880852938740773945344 : Int) = (1333586176547743025084296875 : Int) * 1008734777768361089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082P03AtanValue.lo) = N3.frac (1333586176547743025084296875) (4332482880852938740773945344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1043626243021300943636874266933523 : Int) * 4332482880852938740773945344 + (1333586176547743025084296875 : Int) * 1386394521872940397047662510080000) * (1386394521872940397047662510080000 : Int) = (-616878666526023175609899266933523 : Int) * 1386394521872940397047662510080000 * 4332482880852938740773945344 := rfl
  have hBridge57 : ((q11EdgeS003G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P03AtanValue.lo)) = N3.frac (-616878666526023175609899266933523) (1386394521872940397047662510080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((629046483583 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-470465144193 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.hi) - (1 : Rat)) = N3.frac (-470465144193) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260918472210451361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2218286000342458104759 : Int) * (-470465144193 : Int) * (1386394521872940397047662510080000 : Int) = (-1043626243012427799635504434514487 : Int) * 1260918472210451361250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1043626243012427799635504434514487) (1386394521872940397047662510080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1083120720213234685193486336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (199392882187 : Int) * (1083120720213234685193486336 : Int) = (333396544137353770871796875 : Int) * 1008734777768361089 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082P03AtanValue.hi) = N3.frac (333396544137353770871796875) (1083120720213234685193486336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083120720213234685193486336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1043626243012427799635504434514487 : Int) * 1083120720213234685193486336 + (333396544137353770871796875 : Int) * 1386394521872940397047662510080000) * (1386394521872940397047662510080000 : Int) = (-616878666516614972919604434514487 : Int) * 1386394521872940397047662510080000 * 1083120720213234685193486336 := rfl
  have hBridge77 : ((q11EdgeS003G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P03AtanValue.hi)) = N3.frac (-616878666516614972919604434514487) (1386394521872940397047662510080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1386394521872940397047662510080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-489229621202 : Int) * 1386394521872940397047662510080000 ≤ (-616878666526023175609899266933523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110509142810364380507901003825152 rfl
  have hInt80 : (-616878666526023175609899266933523 : Int) * 1099511627776 < ((-489229621202 : Int)+1) * 1386394521872940397047662510080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1275885379062576016539761506254847 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P03AtanValue.lo))) = N3.frac (-489229621202) 1099511627776 := root129_rdn_cert (-489229621202 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1386394521872940397047662510080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-489229621194 : Int)-1) * 1386394521872940397047662510080000 < (-616878666516614972919604434514487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750175744152395191589671522009087 rfl
  have hInt84 : (-616878666516614972919604434514487 : Int) * 1099511627776 ≤ (-489229621194 : Int) * 1386394521872940397047662510080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 636218777720545205457990988070912 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P03AtanValue.hi))) = N3.frac (-489229621194) 1099511627776 := root129_rup_cert (-489229621194 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082P03.g.lo = N3.frac (-244614810601) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-489229621202 : Int) * 549755813888 = (-244614810601 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P03AtanValue.lo))) = q11EdgeS003G001082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082P03.g.hi = N3.frac (-244614810597) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-489229621194 : Int) * 549755813888 = (-244614810597 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P03AtanValue.hi))) = q11EdgeS003G001082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082P03.l.lo = N3.frac (629046483579) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (629046483579 : Int) * 1099511627776 = (629046483579 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.lo) = q11EdgeS003G001082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082P03.l.hi = N3.frac (629046483583) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (629046483583 : Int) * 1099511627776 = (629046483583 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P03LogValue.hi) = q11EdgeS003G001082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082P03.a.lo = N3.frac (797571528747) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (797571528747 : Int) * 549755813888 = (797571528747 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G001082P03AtanValue.lo = q11EdgeS003G001082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082P03.a.hi = N3.frac (199392882187) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (199392882187 : Int) * 137438953472 = (199392882187 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G001082P03AtanValue.hi = q11EdgeS003G001082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082P03_exact : edge (q11EdgeS003G001082X - pinnedEdge 3) q11EdgeS003G001082Y = q11EdgeS003G001082P03 := by
  rw [q11EdgeS003G001082P03U_exact]
  exact q11EdgeS003G001082P03AtU_exact

end Li2Lean.P0.Q11Data
end
