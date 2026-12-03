/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G017.Coordinates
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
def q11EdgeS001G017082P00U : Rat := ((2694525759872156469039 : Rat) / 1252434383128044805000)
def q11EdgeS001G017082P00LogArgument : Rat := ((7276426756316846927544424857688576165583521 : Rat) / 1568591884041326121709456102087488025000000)
def q11EdgeS001G017082P00AtanArgument : Rat := ((2694525759872156469039 : Rat) / 126323733725000000000)
theorem q11EdgeS001G017082P00U_exact : q11EdgeS001G017082X - pinnedEdge 0 = q11EdgeS001G017082P00U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 32 - (8 : Int) * 1252434383128044805000) * (1252434383128044805000 : Int) = (2694525759872156469039 : Int) * 1252434383128044805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G017082X - pinnedEdge 0) = N3.frac (2694525759872156469039) (1252434383128044805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082P00U = N3.frac (2694525759872156469039) (1252434383128044805000) := rfl
  have hInt9 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2694525759872156469039 : Int) * 1252434383128044805000 = (2694525759872156469039 : Int) * 1252434383128044805000 := rfl
  have hBridge12 : (q11EdgeS001G017082X - pinnedEdge 0) = q11EdgeS001G017082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082P00LogArgument_exact : q11EdgeS001G017082P00U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082P00LogArgument := by
  have hBridge1 : q11EdgeS001G017082P00U = N3.frac (2694525759872156469039) (1252434383128044805000) := rfl
  have hInt2 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2694525759872156469039 : Int) * (2694525759872156469039 : Int) * (1568591884041326121709456102087488025000000 : Int) = (7260469070614622225168799857688576165583521 : Int) * 1252434383128044805000 * 1252434383128044805000 := rfl
  have hBridge6 : (q11EdgeS001G017082P00U * q11EdgeS001G017082P00U) = N3.frac (7260469070614622225168799857688576165583521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00U ^ 2) = (q11EdgeS001G017082P00U * q11EdgeS001G017082P00U) := pow_two q11EdgeS001G017082P00U
  have hBridge8 : (q11EdgeS001G017082P00U ^ 2) = N3.frac (7260469070614622225168799857688576165583521) (1568591884041326121709456102087488025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt10 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25264746745000000 : Int) * (25264746745000000 : Int) * (62743675361653044868378244083499521 : Int) = (638307428088988095025000000000000 : Int) * 250486876625608961 * 250486876625608961 := rfl
  have hBridge14 : (q11EdgeS001G017082Y * q11EdgeS001G017082Y) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G017082Y ^ 2) = (q11EdgeS001G017082Y * q11EdgeS001G017082Y) := pow_two q11EdgeS001G017082Y
  have hBridge16 : (q11EdgeS001G017082Y ^ 2) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := hBridge15.trans hBridge14
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7260469070614622225168799857688576165583521 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 1568591884041326121709456102087488025000000) * (1568591884041326121709456102087488025000000 : Int) = (7276426756316846927544424857688576165583521 : Int) * 1568591884041326121709456102087488025000000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082P00U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (7276426756316846927544424857688576165583521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082P00LogArgument = N3.frac (7276426756316846927544424857688576165583521) (1568591884041326121709456102087488025000000) := rfl
  have hInt23 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7276426756316846927544424857688576165583521 : Int) * 1568591884041326121709456102087488025000000 = (7276426756316846927544424857688576165583521 : Int) * 1568591884041326121709456102087488025000000 := rfl
  have hBridge26 : ((q11EdgeS001G017082P00U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082P00AtanArgument_exact : q11EdgeS001G017082P00U / q11EdgeS001G017082Y = q11EdgeS001G017082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G017082P00U = N3.frac (2694525759872156469039) (1252434383128044805000) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2694525759872156469039 : Int) * 250486876625608961 * (126323733725000000000 : Int) = (2694525759872156469039 : Int) * 1252434383128044805000 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082P00U / q11EdgeS001G017082Y) = N3.frac (2694525759872156469039) (126323733725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082P00AtanArgument = N3.frac (2694525759872156469039) (126323733725000000000) := rfl
  have hInt10 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2694525759872156469039 : Int) * 126323733725000000000 = (2694525759872156469039 : Int) * 126323733725000000000 := rfl
  have hBridge13 : (q11EdgeS001G017082P00U / q11EdgeS001G017082Y) = q11EdgeS001G017082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082P00LogK : Int := 2
def q11EdgeS001G017082P00LogDown : Rat := ((1275111121737 : Rat) / 1099511627776)
def q11EdgeS001G017082P00LogUp : Rat := ((637555560869 : Rat) / 549755813888)
def q11EdgeS001G017082P00LogY : Rat := ((175599493961 : Rat) / 2374622749513)
theorem q11EdgeS001G017082P00LogK_exact : logRed q11EdgeS001G017082P00LogArgument = q11EdgeS001G017082P00LogK := by
  have hBridge1 : q11EdgeS001G017082P00LogArgument = N3.frac (7276426756316846927544424857688576165583521) (1568591884041326121709456102087488025000000) := rfl
  have hInt2 : (1568591884041326121709456102087488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (66213042108028854366027131692828347758881 : Int) * 7276426756316846927544424857688576165583521 + (-307150863212869870572393096632451000033279 : Int) * 1568591884041326121709456102087488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082P00LogArgument.num = (7276426756316846927544424857688576165583521 : Int) ∧ q11EdgeS001G017082P00LogArgument.den = (1568591884041326121709456102087488025000000 : Nat) := N3.canonical hInt2 (66213042108028854366027131692828347758881) (-307150863212869870572393096632451000033279) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7276426756316846927544424857688576165583521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7276426756316846927544424857688576165583521 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7276426756316846927544424857688576165583521 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1568591884041326121709456102087488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1568591884041326121709456102087488025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1568591884041326121709456102087488025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6274367536165304486837824408349952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7276426756316846927544424857688576165583521 : Int) * 1 * (6274367536165304486837824408349952100000000 : Int) = (7276426756316846927544424857688576165583521 : Int) * 1568591884041326121709456102087488025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082P00LogArgument / pow2z (2 : Int)) = N3.frac (7276426756316846927544424857688576165583521) (6274367536165304486837824408349952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6274367536165304486837824408349952100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6274367536165304486837824408349952099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7276426756316846927544424857688576165583521 : Int) * 3 ≤ (4 : Int) * 6274367536165304486837824408349952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3268189875710677164718023060334079903249437 rfl
  have hBridge42 : (q11EdgeS001G017082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6274367536165304486837824408349952100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6274367536165304486837824408349952099999999 rfl
  have hInt45 : (2 : Int) * 6274367536165304486837824408349952100000000 ≤ (7276426756316846927544424857688576165583521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9280545196619931808957625756365824296750563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G017082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G017082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7276426756316846927544424857688576165583521 : Int) - (Nat.log2 1568591884041326121709456102087488025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G017082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G017082P00LogDown_exact : rdn (q11EdgeS001G017082P00LogArgument / pow2z q11EdgeS001G017082P00LogK) = q11EdgeS001G017082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G017082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P00LogArgument = N3.frac (7276426756316846927544424857688576165583521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6274367536165304486837824408349952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7276426756316846927544424857688576165583521 : Int) * 1 * (6274367536165304486837824408349952100000000 : Int) = (7276426756316846927544424857688576165583521 : Int) * 1568591884041326121709456102087488025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P00LogArgument / pow2z q11EdgeS001G017082P00LogK) = N3.frac (7276426756316846927544424857688576165583521) (6274367536165304486837824408349952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6274367536165304486837824408349952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1275111121737 : Int) * 6274367536165304486837824408349952100000000 ≤ (7276426756316846927544424857688576165583521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 817736044257472499137757219274885891479296 rfl
  have hInt18 : (7276426756316846927544424857688576165583521 : Int) * 1099511627776 < ((1275111121737 : Int)+1) * 6274367536165304486837824408349952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5456631491907831987700067189075066208520703 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082P00LogArgument / pow2z q11EdgeS001G017082P00LogK)) = N3.frac (1275111121737) 1099511627776 := root129_rdn_cert (1275111121737 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P00LogDown = N3.frac (1275111121737) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275111121737 : Int) * 1099511627776 = (1275111121737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082P00LogArgument / pow2z q11EdgeS001G017082P00LogK)) = q11EdgeS001G017082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P00LogUp_exact : rup (q11EdgeS001G017082P00LogArgument / pow2z q11EdgeS001G017082P00LogK) = q11EdgeS001G017082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G017082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P00LogArgument = N3.frac (7276426756316846927544424857688576165583521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6274367536165304486837824408349952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7276426756316846927544424857688576165583521 : Int) * 1 * (6274367536165304486837824408349952100000000 : Int) = (7276426756316846927544424857688576165583521 : Int) * 1568591884041326121709456102087488025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P00LogArgument / pow2z q11EdgeS001G017082P00LogK) = N3.frac (7276426756316846927544424857688576165583521) (6274367536165304486837824408349952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6274367536165304486837824408349952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1275111121738 : Int)-1) * 6274367536165304486837824408349952100000000 < (7276426756316846927544424857688576165583521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817736044257472499137757219274885891479295 rfl
  have hInt18 : (7276426756316846927544424857688576165583521 : Int) * 1099511627776 ≤ (1275111121738 : Int) * 6274367536165304486837824408349952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5456631491907831987700067189075066208520704 rfl
  have hBridge19 : (rup (q11EdgeS001G017082P00LogArgument / pow2z q11EdgeS001G017082P00LogK)) = N3.frac (1275111121738) 1099511627776 := root129_rup_cert (1275111121738 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P00LogUp = N3.frac (637555560869) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275111121738 : Int) * 549755813888 = (637555560869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082P00LogArgument / pow2z q11EdgeS001G017082P00LogK)) = q11EdgeS001G017082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P00LogY_exact : logCoordinate q11EdgeS001G017082P00LogDown = q11EdgeS001G017082P00LogY := by
  have hBridge1 : q11EdgeS001G017082P00LogDown = N3.frac (1275111121737) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1275111121737 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (175599493961 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082P00LogDown - (1 : Rat)) = N3.frac (175599493961) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1275111121737 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2374622749513 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082P00LogDown + (1 : Rat)) = N3.frac (2374622749513) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175599493961 : Int) * 1099511627776 * (2374622749513 : Int) = (175599493961 : Int) * 1099511627776 * (2374622749513 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082P00LogDown - (1 : Rat)) / (q11EdgeS001G017082P00LogDown + (1 : Rat))) = N3.frac (175599493961) (2374622749513) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082P00LogDown = ((q11EdgeS001G017082P00LogDown - (1 : Rat)) / (q11EdgeS001G017082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082P00LogDown = N3.frac (175599493961) (2374622749513) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt23 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175599493961 : Int) * 2374622749513 = (175599493961 : Int) * 2374622749513 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082P00LogDown = q11EdgeS001G017082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082P00LogH0 : Rat := ((2827124596377264612303556570461719628229078584320263567648081113447167167352660976341078512164962348473078592598871563582729076 : Rat) / 2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255)
def q11EdgeS001G017082P00LogH1 : Rat := ((167366719502142123558575684476017525221535294914186468204633456662236723631479353942288817205815303301 : Rat) / 500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895)
def q11EdgeS001G017082P00LogH2 : Rat := ((17819815225129830764032758466548369564955315802370030143077272521230461402016 : Rat) / 88750936369633976868427240808408868767885612433708729438238051389641902915455)
def q11EdgeS001G017082P00LogH3 : Rat := ((451613683176723482452309958836897537857636109214585 : Rat) / 3147847548681249297967708357223248721343350137321539)
def q11EdgeS001G017082P00LogH4 : Rat := ((62304681868065712838334548 : Rat) / 558244487047963314231979731)
def q11EdgeS001G017082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P00LogP1 : Rat := ((30835182279359275469521 : Rat) / 5638833202504679941737169)
def q11EdgeS001G017082P00LogP2 : Rat := ((950808466201312283023235766499717534999969441 : Rat) / 31796439885669184827956650072962108296397476134561)
def q11EdgeS001G017082P00LogP3 : Rat := ((29318352368075477114142130382200589461098486312765726810635926907761 : Rat) / 179294820948755508825105536986684583369465883704462079673208184625539197809)
def q11EdgeS001G017082P00LogP4 : Rat := ((904036739400092002057087918299888617176410520984956913864317420662899295263695870933852481 : Rat) / 1011013589402974203533603191195808452015588774954440441438622201155382978465988288113657554178662721)
def q11EdgeS001G017082P00LogP5 : Rat := ((27876137646639456216812550898615382455725037684522559371179844558662178577873546362836003548866893065844625731601 : Rat) / 5700936996108924575830166520158540723152500865652756393303788354326944013374922289566565920765443007232011273049510080376849)
def q11EdgeS001G017082P00LogP6 : Rat := ((859565785578636936680283165953870018333725936106970814206512387450031822001524949546395907244474798593862558800214392576834467402033121 : Rat) / 32146632819046297257748432996046820019635347656881956930604860178452017745247213437329008086507498777160601568683320109854840968926625707527230400481)
theorem q11EdgeS001G017082P00LogH6_exact : hsum (q11EdgeS001G017082P00LogY ^ 2) 6 0 = q11EdgeS001G017082P00LogH6 := by
  have hBridge1 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt2 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge6 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge8 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082P00LogH5_exact : hsum (q11EdgeS001G017082P00LogY ^ 2) 5 1 = q11EdgeS001G017082P00LogH5 := by
  have hBridge1 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt2 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge6 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge8 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30835182279359275469521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5638833202504679941737169 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH6)) = q11EdgeS001G017082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P00LogY ^ 2) 5 0 q11EdgeS001G017082P00LogH6 q11EdgeS001G017082P00LogH5 q11EdgeS001G017082P00LogH6_exact hBridge32
theorem q11EdgeS001G017082P00LogH4_exact : hsum (q11EdgeS001G017082P00LogY ^ 2) 4 2 = q11EdgeS001G017082P00LogH4 := by
  have hBridge1 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt2 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge6 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge8 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P00LogH4 = N3.frac (62304681868065712838334548) (558244487047963314231979731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62027165227551479359108859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30835182279359275469521 : Int) * (1 : Int) * (62027165227551479359108859 : Int) = (30835182279359275469521 : Int) * 5638833202504679941737169 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH5) = N3.frac (30835182279359275469521) (62027165227551479359108859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62027165227551479359108859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558244487047963314231979731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62027165227551479359108859 + (30835182279359275469521 : Int) * 9) * (558244487047963314231979731 : Int) = (62304681868065712838334548 : Int) * 9 * 62027165227551479359108859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH5)) = N3.frac (62304681868065712838334548) (558244487047963314231979731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558244487047963314231979731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558244487047963314231979731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62304681868065712838334548 : Int) * 558244487047963314231979731 = (62304681868065712838334548 : Int) * 558244487047963314231979731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH5)) = q11EdgeS001G017082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P00LogY ^ 2) 4 1 q11EdgeS001G017082P00LogH5 q11EdgeS001G017082P00LogH4 q11EdgeS001G017082P00LogH5_exact hBridge32
theorem q11EdgeS001G017082P00LogH3_exact : hsum (q11EdgeS001G017082P00LogY ^ 2) 3 3 = q11EdgeS001G017082P00LogH3 := by
  have hBridge1 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt2 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge6 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge8 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P00LogH3 = N3.frac (451613683176723482452309958836897537857636109214585) (3147847548681249297967708357223248721343350137321539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P00LogH4 = N3.frac (62304681868065712838334548) (558244487047963314231979731) := rfl
  have hInt19 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558244487047963314231979731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3147847548681249297967708357223248721343350137321539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30835182279359275469521 : Int) * (62304681868065712838334548 : Int) * (3147847548681249297967708357223248721343350137321539 : Int) = (1921176222259297028351622090719149094300375311508 : Int) * 5638833202504679941737169 * 558244487047963314231979731 := rfl
  have hBridge23 : ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH4) = N3.frac (1921176222259297028351622090719149094300375311508) (3147847548681249297967708357223248721343350137321539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3147847548681249297967708357223248721343350137321539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3147847548681249297967708357223248721343350137321539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3147847548681249297967708357223248721343350137321539 + (1921176222259297028351622090719149094300375311508 : Int) * 7) * (3147847548681249297967708357223248721343350137321539 : Int) = (451613683176723482452309958836897537857636109214585 : Int) * 7 * 3147847548681249297967708357223248721343350137321539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH4)) = N3.frac (451613683176723482452309958836897537857636109214585) (3147847548681249297967708357223248721343350137321539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3147847548681249297967708357223248721343350137321539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3147847548681249297967708357223248721343350137321539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (451613683176723482452309958836897537857636109214585 : Int) * 3147847548681249297967708357223248721343350137321539 = (451613683176723482452309958836897537857636109214585 : Int) * 3147847548681249297967708357223248721343350137321539 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH4)) = q11EdgeS001G017082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P00LogY ^ 2) 3 2 q11EdgeS001G017082P00LogH4 q11EdgeS001G017082P00LogH3 q11EdgeS001G017082P00LogH4_exact hBridge32
theorem q11EdgeS001G017082P00LogH2_exact : hsum (q11EdgeS001G017082P00LogY ^ 2) 2 4 = q11EdgeS001G017082P00LogH2 := by
  have hBridge1 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt2 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge6 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge8 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P00LogH2 = N3.frac (17819815225129830764032758466548369564955315802370030143077272521230461402016) (88750936369633976868427240808408868767885612433708729438238051389641902915455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P00LogH3 = N3.frac (451613683176723482452309958836897537857636109214585) (3147847548681249297967708357223248721343350137321539) := rfl
  have hInt19 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3147847548681249297967708357223248721343350137321539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17750187273926795373685448161681773753577122486741745887647610277928380583091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30835182279359275469521 : Int) * (451613683176723482452309958836897537857636109214585 : Int) * (17750187273926795373685448161681773753577122486741745887647610277928380583091 : Int) = (13925590240607078069462060973319162275638663125656851085932448660416163785 : Int) * 5638833202504679941737169 * 3147847548681249297967708357223248721343350137321539 := rfl
  have hBridge23 : ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH3) = N3.frac (13925590240607078069462060973319162275638663125656851085932448660416163785) (17750187273926795373685448161681773753577122486741745887647610277928380583091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17750187273926795373685448161681773753577122486741745887647610277928380583091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88750936369633976868427240808408868767885612433708729438238051389641902915455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17750187273926795373685448161681773753577122486741745887647610277928380583091 + (13925590240607078069462060973319162275638663125656851085932448660416163785 : Int) * 5) * (88750936369633976868427240808408868767885612433708729438238051389641902915455 : Int) = (17819815225129830764032758466548369564955315802370030143077272521230461402016 : Int) * 5 * 17750187273926795373685448161681773753577122486741745887647610277928380583091 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH3)) = N3.frac (17819815225129830764032758466548369564955315802370030143077272521230461402016) (88750936369633976868427240808408868767885612433708729438238051389641902915455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88750936369633976868427240808408868767885612433708729438238051389641902915455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88750936369633976868427240808408868767885612433708729438238051389641902915455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17819815225129830764032758466548369564955315802370030143077272521230461402016 : Int) * 88750936369633976868427240808408868767885612433708729438238051389641902915455 = (17819815225129830764032758466548369564955315802370030143077272521230461402016 : Int) * 88750936369633976868427240808408868767885612433708729438238051389641902915455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH3)) = q11EdgeS001G017082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P00LogY ^ 2) 2 3 q11EdgeS001G017082P00LogH3 q11EdgeS001G017082P00LogH2 q11EdgeS001G017082P00LogH3_exact hBridge32
theorem q11EdgeS001G017082P00LogH1_exact : hsum (q11EdgeS001G017082P00LogY ^ 2) 1 5 = q11EdgeS001G017082P00LogH1 := by
  have hBridge1 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt2 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge6 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge8 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P00LogH1 = N3.frac (167366719502142123558575684476017525221535294914186468204633456662236723631479353942288817205815303301) (500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P00LogH2 = N3.frac (17819815225129830764032758466548369564955315802370030143077272521230461402016) (88750936369633976868427240808408868767885612433708729438238051389641902915455) := rfl
  have hInt19 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88750936369633976868427240808408868767885612433708729438238051389641902915455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30835182279359275469521 : Int) * (17819815225129830764032758466548369564955315802370030143077272521230461402016 : Int) * (500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895 : Int) = (549477250651379975531157928709130638963147046703795367260793471598532184591286403535320766335954336 : Int) * 5638833202504679941737169 * 88750936369633976868427240808408868767885612433708729438238051389641902915455 := rfl
  have hBridge23 : ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH2) = N3.frac (549477250651379975531157928709130638963147046703795367260793471598532184591286403535320766335954336) (500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895 + (549477250651379975531157928709130638963147046703795367260793471598532184591286403535320766335954336 : Int) * 3) * (500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895 : Int) = (167366719502142123558575684476017525221535294914186468204633456662236723631479353942288817205815303301 : Int) * 3 * 500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH2)) = N3.frac (167366719502142123558575684476017525221535294914186468204633456662236723631479353942288817205815303301) (500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167366719502142123558575684476017525221535294914186468204633456662236723631479353942288817205815303301 : Int) * 500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895 = (167366719502142123558575684476017525221535294914186468204633456662236723631479353942288817205815303301 : Int) * 500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH2)) = q11EdgeS001G017082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P00LogY ^ 2) 1 4 q11EdgeS001G017082P00LogH2 q11EdgeS001G017082P00LogH1 q11EdgeS001G017082P00LogH2_exact hBridge32
theorem q11EdgeS001G017082P00LogH0_exact : hsum (q11EdgeS001G017082P00LogY ^ 2) 0 6 = q11EdgeS001G017082P00LogH0 := by
  have hBridge1 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt2 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge6 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge8 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P00LogH0 = N3.frac (2827124596377264612303556570461719628229078584320263567648081113447167167352660976341078512164962348473078592598871563582729076) (2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P00LogH1 = N3.frac (167366719502142123558575684476017525221535294914186468204633456662236723631479353942288817205815303301) (500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895) := rfl
  have hInt19 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30835182279359275469521 : Int) * (167366719502142123558575684476017525221535294914186468204633456662236723631479353942288817205815303301 : Int) * (2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255 : Int) = (5160783303346947267624142983241970268590655822149152962705878055329880732074443005628381386068059893233012439364073796188821 : Int) * 5638833202504679941737169 * 500451726754472230749133579641925183747716443602448018512117989571914574340664202616260489318438046895 := rfl
  have hBridge23 : ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH1) = N3.frac (5160783303346947267624142983241970268590655822149152962705878055329880732074443005628381386068059893233012439364073796188821) (2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255 + (5160783303346947267624142983241970268590655822149152962705878055329880732074443005628381386068059893233012439364073796188821 : Int) * 1) * (2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255 : Int) = (2827124596377264612303556570461719628229078584320263567648081113447167167352660976341078512164962348473078592598871563582729076 : Int) * 1 * 2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH1)) = N3.frac (2827124596377264612303556570461719628229078584320263567648081113447167167352660976341078512164962348473078592598871563582729076) (2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2827124596377264612303556570461719628229078584320263567648081113447167167352660976341078512164962348473078592598871563582729076 : Int) * 2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255 = (2827124596377264612303556570461719628229078584320263567648081113447167167352660976341078512164962348473078592598871563582729076 : Int) * 2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P00LogY ^ 2) * q11EdgeS001G017082P00LogH1)) = q11EdgeS001G017082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P00LogY ^ 2) 0 5 q11EdgeS001G017082P00LogH1 q11EdgeS001G017082P00LogH0 q11EdgeS001G017082P00LogH1_exact hBridge32
theorem q11EdgeS001G017082P00LogP0_exact : (q11EdgeS001G017082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P00LogP0 := by
  have hBridge1 : q11EdgeS001G017082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082P00LogP1_exact : (q11EdgeS001G017082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P00LogP1 := by
  have hBridge1 : q11EdgeS001G017082P00LogP1 = N3.frac (30835182279359275469521) (5638833202504679941737169) := rfl
  have hBridge2 : q11EdgeS001G017082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt4 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge8 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge10 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30835182279359275469521 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 1 * 5638833202504679941737169 := rfl
  have hBridge15 : (q11EdgeS001G017082P00LogP0 * (q11EdgeS001G017082P00LogY ^ 2)) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30835182279359275469521 : Int) * 5638833202504679941737169 = (30835182279359275469521 : Int) * 5638833202504679941737169 := rfl
  have hBridge19 : (q11EdgeS001G017082P00LogP0 * (q11EdgeS001G017082P00LogY ^ 2)) = q11EdgeS001G017082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P00LogY ^ 2) 0 q11EdgeS001G017082P00LogP0 q11EdgeS001G017082P00LogP1 q11EdgeS001G017082P00LogP0_exact hBridge19
theorem q11EdgeS001G017082P00LogP2_exact : (q11EdgeS001G017082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P00LogP2 := by
  have hBridge1 : q11EdgeS001G017082P00LogP2 = N3.frac (950808466201312283023235766499717534999969441) (31796439885669184827956650072962108296397476134561) := rfl
  have hBridge2 : q11EdgeS001G017082P00LogP1 = N3.frac (30835182279359275469521) (5638833202504679941737169) := rfl
  have hBridge3 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt4 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge8 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge10 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge9.trans hBridge8
  have hInt11 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31796439885669184827956650072962108296397476134561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30835182279359275469521 : Int) * (30835182279359275469521 : Int) * (31796439885669184827956650072962108296397476134561 : Int) = (950808466201312283023235766499717534999969441 : Int) * 5638833202504679941737169 * 5638833202504679941737169 := rfl
  have hBridge15 : (q11EdgeS001G017082P00LogP1 * (q11EdgeS001G017082P00LogY ^ 2)) = N3.frac (950808466201312283023235766499717534999969441) (31796439885669184827956650072962108296397476134561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31796439885669184827956650072962108296397476134561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31796439885669184827956650072962108296397476134561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (950808466201312283023235766499717534999969441 : Int) * 31796439885669184827956650072962108296397476134561 = (950808466201312283023235766499717534999969441 : Int) * 31796439885669184827956650072962108296397476134561 := rfl
  have hBridge19 : (q11EdgeS001G017082P00LogP1 * (q11EdgeS001G017082P00LogY ^ 2)) = q11EdgeS001G017082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P00LogY ^ 2) 1 q11EdgeS001G017082P00LogP1 q11EdgeS001G017082P00LogP2 q11EdgeS001G017082P00LogP1_exact hBridge19
theorem q11EdgeS001G017082P00LogP3_exact : (q11EdgeS001G017082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P00LogP3 := by
  have hBridge1 : q11EdgeS001G017082P00LogP3 = N3.frac (29318352368075477114142130382200589461098486312765726810635926907761) (179294820948755508825105536986684583369465883704462079673208184625539197809) := rfl
  have hBridge2 : q11EdgeS001G017082P00LogP2 = N3.frac (950808466201312283023235766499717534999969441) (31796439885669184827956650072962108296397476134561) := rfl
  have hBridge3 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt4 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge8 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge10 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge9.trans hBridge8
  have hInt11 : (31796439885669184827956650072962108296397476134561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179294820948755508825105536986684583369465883704462079673208184625539197809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (950808466201312283023235766499717534999969441 : Int) * (30835182279359275469521 : Int) * (179294820948755508825105536986684583369465883704462079673208184625539197809 : Int) = (29318352368075477114142130382200589461098486312765726810635926907761 : Int) * 31796439885669184827956650072962108296397476134561 * 5638833202504679941737169 := rfl
  have hBridge15 : (q11EdgeS001G017082P00LogP2 * (q11EdgeS001G017082P00LogY ^ 2)) = N3.frac (29318352368075477114142130382200589461098486312765726810635926907761) (179294820948755508825105536986684583369465883704462079673208184625539197809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179294820948755508825105536986684583369465883704462079673208184625539197809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179294820948755508825105536986684583369465883704462079673208184625539197809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29318352368075477114142130382200589461098486312765726810635926907761 : Int) * 179294820948755508825105536986684583369465883704462079673208184625539197809 = (29318352368075477114142130382200589461098486312765726810635926907761 : Int) * 179294820948755508825105536986684583369465883704462079673208184625539197809 := rfl
  have hBridge19 : (q11EdgeS001G017082P00LogP2 * (q11EdgeS001G017082P00LogY ^ 2)) = q11EdgeS001G017082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P00LogY ^ 2) 2 q11EdgeS001G017082P00LogP2 q11EdgeS001G017082P00LogP3 q11EdgeS001G017082P00LogP2_exact hBridge19
theorem q11EdgeS001G017082P00LogP4_exact : (q11EdgeS001G017082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P00LogP4 := by
  have hBridge1 : q11EdgeS001G017082P00LogP4 = N3.frac (904036739400092002057087918299888617176410520984956913864317420662899295263695870933852481) (1011013589402974203533603191195808452015588774954440441438622201155382978465988288113657554178662721) := rfl
  have hBridge2 : q11EdgeS001G017082P00LogP3 = N3.frac (29318352368075477114142130382200589461098486312765726810635926907761) (179294820948755508825105536986684583369465883704462079673208184625539197809) := rfl
  have hBridge3 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt4 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge8 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge10 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge9.trans hBridge8
  have hInt11 : (179294820948755508825105536986684583369465883704462079673208184625539197809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1011013589402974203533603191195808452015588774954440441438622201155382978465988288113657554178662721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29318352368075477114142130382200589461098486312765726810635926907761 : Int) * (30835182279359275469521 : Int) * (1011013589402974203533603191195808452015588774954440441438622201155382978465988288113657554178662721 : Int) = (904036739400092002057087918299888617176410520984956913864317420662899295263695870933852481 : Int) * 179294820948755508825105536986684583369465883704462079673208184625539197809 * 5638833202504679941737169 := rfl
  have hBridge15 : (q11EdgeS001G017082P00LogP3 * (q11EdgeS001G017082P00LogY ^ 2)) = N3.frac (904036739400092002057087918299888617176410520984956913864317420662899295263695870933852481) (1011013589402974203533603191195808452015588774954440441438622201155382978465988288113657554178662721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1011013589402974203533603191195808452015588774954440441438622201155382978465988288113657554178662721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1011013589402974203533603191195808452015588774954440441438622201155382978465988288113657554178662721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (904036739400092002057087918299888617176410520984956913864317420662899295263695870933852481 : Int) * 1011013589402974203533603191195808452015588774954440441438622201155382978465988288113657554178662721 = (904036739400092002057087918299888617176410520984956913864317420662899295263695870933852481 : Int) * 1011013589402974203533603191195808452015588774954440441438622201155382978465988288113657554178662721 := rfl
  have hBridge19 : (q11EdgeS001G017082P00LogP3 * (q11EdgeS001G017082P00LogY ^ 2)) = q11EdgeS001G017082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P00LogY ^ 2) 3 q11EdgeS001G017082P00LogP3 q11EdgeS001G017082P00LogP4 q11EdgeS001G017082P00LogP3_exact hBridge19
theorem q11EdgeS001G017082P00LogP5_exact : (q11EdgeS001G017082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P00LogP5 := by
  have hBridge1 : q11EdgeS001G017082P00LogP5 = N3.frac (27876137646639456216812550898615382455725037684522559371179844558662178577873546362836003548866893065844625731601) (5700936996108924575830166520158540723152500865652756393303788354326944013374922289566565920765443007232011273049510080376849) := rfl
  have hBridge2 : q11EdgeS001G017082P00LogP4 = N3.frac (904036739400092002057087918299888617176410520984956913864317420662899295263695870933852481) (1011013589402974203533603191195808452015588774954440441438622201155382978465988288113657554178662721) := rfl
  have hBridge3 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt4 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge8 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge10 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge9.trans hBridge8
  have hInt11 : (1011013589402974203533603191195808452015588774954440441438622201155382978465988288113657554178662721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5700936996108924575830166520158540723152500865652756393303788354326944013374922289566565920765443007232011273049510080376849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (904036739400092002057087918299888617176410520984956913864317420662899295263695870933852481 : Int) * (30835182279359275469521 : Int) * (5700936996108924575830166520158540723152500865652756393303788354326944013374922289566565920765443007232011273049510080376849 : Int) = (27876137646639456216812550898615382455725037684522559371179844558662178577873546362836003548866893065844625731601 : Int) * 1011013589402974203533603191195808452015588774954440441438622201155382978465988288113657554178662721 * 5638833202504679941737169 := rfl
  have hBridge15 : (q11EdgeS001G017082P00LogP4 * (q11EdgeS001G017082P00LogY ^ 2)) = N3.frac (27876137646639456216812550898615382455725037684522559371179844558662178577873546362836003548866893065844625731601) (5700936996108924575830166520158540723152500865652756393303788354326944013374922289566565920765443007232011273049510080376849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5700936996108924575830166520158540723152500865652756393303788354326944013374922289566565920765443007232011273049510080376849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5700936996108924575830166520158540723152500865652756393303788354326944013374922289566565920765443007232011273049510080376849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27876137646639456216812550898615382455725037684522559371179844558662178577873546362836003548866893065844625731601 : Int) * 5700936996108924575830166520158540723152500865652756393303788354326944013374922289566565920765443007232011273049510080376849 = (27876137646639456216812550898615382455725037684522559371179844558662178577873546362836003548866893065844625731601 : Int) * 5700936996108924575830166520158540723152500865652756393303788354326944013374922289566565920765443007232011273049510080376849 := rfl
  have hBridge19 : (q11EdgeS001G017082P00LogP4 * (q11EdgeS001G017082P00LogY ^ 2)) = q11EdgeS001G017082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P00LogY ^ 2) 4 q11EdgeS001G017082P00LogP4 q11EdgeS001G017082P00LogP5 q11EdgeS001G017082P00LogP4_exact hBridge19
theorem q11EdgeS001G017082P00LogP6_exact : (q11EdgeS001G017082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P00LogP6 := by
  have hBridge1 : q11EdgeS001G017082P00LogP6 = N3.frac (859565785578636936680283165953870018333725936106970814206512387450031822001524949546395907244474798593862558800214392576834467402033121) (32146632819046297257748432996046820019635347656881956930604860178452017745247213437329008086507498777160601568683320109854840968926625707527230400481) := rfl
  have hBridge2 : q11EdgeS001G017082P00LogP5 = N3.frac (27876137646639456216812550898615382455725037684522559371179844558662178577873546362836003548866893065844625731601) (5700936996108924575830166520158540723152500865652756393303788354326944013374922289566565920765443007232011273049510080376849) := rfl
  have hBridge3 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hInt4 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge8 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge10 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge9.trans hBridge8
  have hInt11 : (5700936996108924575830166520158540723152500865652756393303788354326944013374922289566565920765443007232011273049510080376849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32146632819046297257748432996046820019635347656881956930604860178452017745247213437329008086507498777160601568683320109854840968926625707527230400481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27876137646639456216812550898615382455725037684522559371179844558662178577873546362836003548866893065844625731601 : Int) * (30835182279359275469521 : Int) * (32146632819046297257748432996046820019635347656881956930604860178452017745247213437329008086507498777160601568683320109854840968926625707527230400481 : Int) = (859565785578636936680283165953870018333725936106970814206512387450031822001524949546395907244474798593862558800214392576834467402033121 : Int) * 5700936996108924575830166520158540723152500865652756393303788354326944013374922289566565920765443007232011273049510080376849 * 5638833202504679941737169 := rfl
  have hBridge15 : (q11EdgeS001G017082P00LogP5 * (q11EdgeS001G017082P00LogY ^ 2)) = N3.frac (859565785578636936680283165953870018333725936106970814206512387450031822001524949546395907244474798593862558800214392576834467402033121) (32146632819046297257748432996046820019635347656881956930604860178452017745247213437329008086507498777160601568683320109854840968926625707527230400481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32146632819046297257748432996046820019635347656881956930604860178452017745247213437329008086507498777160601568683320109854840968926625707527230400481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32146632819046297257748432996046820019635347656881956930604860178452017745247213437329008086507498777160601568683320109854840968926625707527230400481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (859565785578636936680283165953870018333725936106970814206512387450031822001524949546395907244474798593862558800214392576834467402033121 : Int) * 32146632819046297257748432996046820019635347656881956930604860178452017745247213437329008086507498777160601568683320109854840968926625707527230400481 = (859565785578636936680283165953870018333725936106970814206512387450031822001524949546395907244474798593862558800214392576834467402033121 : Int) * 32146632819046297257748432996046820019635347656881956930604860178452017745247213437329008086507498777160601568683320109854840968926625707527230400481 := rfl
  have hBridge19 : (q11EdgeS001G017082P00LogP5 * (q11EdgeS001G017082P00LogY ^ 2)) = q11EdgeS001G017082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P00LogY ^ 2) 5 q11EdgeS001G017082P00LogP5 q11EdgeS001G017082P00LogP6 q11EdgeS001G017082P00LogP5_exact hBridge19
def q11EdgeS001G017082P00LogPositive : QI := ⟨((1687158353727 : Rat) / 1099511627776), ((1687158353729 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082P00LogPositive_exact : logPos q11EdgeS001G017082P00LogArgument q11EdgeS001G017082P00LogK = q11EdgeS001G017082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082P00LogArgument q11EdgeS001G017082P00LogK q11EdgeS001G017082P00LogDown q11EdgeS001G017082P00LogUp q11EdgeS001G017082P00LogY q11EdgeS001G017082P00LogH0 q11EdgeS001G017082P00LogP6 q11EdgeS001G017082P00LogPositive
    q11EdgeS001G017082P00LogDown_exact q11EdgeS001G017082P00LogUp_exact q11EdgeS001G017082P00LogY_exact q11EdgeS001G017082P00LogH0_exact q11EdgeS001G017082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P00LogDown = N3.frac (1275111121737) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082P00LogUp = N3.frac (637555560869) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G017082P00LogY = N3.frac (175599493961) (2374622749513) := rfl
  have hBridge7 : q11EdgeS001G017082P00LogH0 = N3.frac (2827124596377264612303556570461719628229078584320263567648081113447167167352660976341078512164962348473078592598871563582729076) (2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255) := rfl
  have hBridge8 : q11EdgeS001G017082P00LogP6 = N3.frac (859565785578636936680283165953870018333725936106970814206512387450031822001524949546395907244474798593862558800214392576834467402033121) (32146632819046297257748432996046820019635347656881956930604860178452017745247213437329008086507498777160601568683320109854840968926625707527230400481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1275111121737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1275111121736 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2374622749513 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2374622749512 rfl
  have hInt15 : (0 : Int) * 2374622749513 ≤ (175599493961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175599493961 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G017082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175599493961 : Int) * (2827124596377264612303556570461719628229078584320263567648081113447167167352660976341078512164962348473078592598871563582729076 : Int) * (6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815 : Int) = (496441648488544039765897388293614606838887249991940551637147534454003986896101067472285580073138170946490741892143926424760061904961110036 : Int) * 2374622749513 * 2821963813073917665035932427478477657960487928498114414685375235391837286620586533335450130778894288579845580159507489786540255 := rfl
  have hBridge21 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogH0) = N3.frac (496441648488544039765897388293614606838887249991940551637147534454003986896101067472285580073138170946490741892143926424760061904961110036) (6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (496441648488544039765897388293614606838887249991940551637147534454003986896101067472285580073138170946490741892143926424760061904961110036 : Int) * (6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815 : Int) = (992883296977088079531794776587229213677774499983881103274295068908007973792202134944571160146276341892981483784287852849520123809922220072 : Int) * 1 * 6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogH0)) = N3.frac (992883296977088079531794776587229213677774499983881103274295068908007973792202134944571160146276341892981483784287852849520123809922220072) (6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32146632819046297257748432996046820019635347656881956930604860178452017745247213437329008086507498777160601568683320109854840968926625707527230400481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76336125612348560588636496004739952014706741900628674683032959215116654214361604760451768893175447703713592984203886514445027668945900933961740833908032337715753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175599493961 : Int) * (859565785578636936680283165953870018333725936106970814206512387450031822001524949546395907244474798593862558800214392576834467402033121 : Int) * (76336125612348560588636496004739952014706741900628674683032959215116654214361604760451768893175447703713592984203886514445027668945900933961740833908032337715753 : Int) = (150939316973798077653200923187686559088972066800045093339259724986903555116814607310663177803491268546299659685702254634801127287059966390161482281 : Int) * 2374622749513 * 32146632819046297257748432996046820019635347656881956930604860178452017745247213437329008086507498777160601568683320109854840968926625707527230400481 := rfl
  have hBridge31 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogP6) = N3.frac (150939316973798077653200923187686559088972066800045093339259724986903555116814607310663177803491268546299659685702254634801127287059966390161482281) (76336125612348560588636496004739952014706741900628674683032959215116654214361604760451768893175447703713592984203886514445027668945900933961740833908032337715753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2374622749513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (175599493961 : Int) * (175599493961 : Int) * (5638833202504679941737169 : Int) = (30835182279359275469521 : Int) * 2374622749513 * 2374622749513 := rfl
  have hBridge36 : (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) = N3.frac (30835182279359275469521) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G017082P00LogY ^ 2) = (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogY) := pow_two q11EdgeS001G017082P00LogY
  have hBridge38 : (q11EdgeS001G017082P00LogY ^ 2) = N3.frac (30835182279359275469521) (5638833202504679941737169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5638833202504679941737169 - (30835182279359275469521 : Int) * 1) * (5638833202504679941737169 : Int) = (5607998020225320666267648 : Int) * 1 * 5638833202504679941737169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G017082P00LogY ^ 2)) = N3.frac (5607998020225320666267648) (5638833202504679941737169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76336125612348560588636496004739952014706741900628674683032959215116654214361604760451768893175447703713592984203886514445027668945900933961740833908032337715753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5638833202504679941737169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75918692029331546264819561799701579985887677393583996290374242824551547534325634722702922668233264733164105472769282579919956707428603806990646544252020746878976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5607998020225320666267648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (150939316973798077653200923187686559088972066800045093339259724986903555116814607310663177803491268546299659685702254634801127287059966390161482281 : Int) * 5638833202504679941737169 * (75918692029331546264819561799701579985887677393583996290374242824551547534325634722702922668233264733164105472769282579919956707428603806990646544252020746878976 : Int) = (150939316973798077653200923187686559088972066800045093339259724986903555116814607310663177803491268546299659685702254634801127287059966390161482281 : Int) * 76336125612348560588636496004739952014706741900628674683032959215116654214361604760451768893175447703713592984203886514445027668945900933961740833908032337715753 * (5607998020225320666267648 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogP6) / ((1 : Rat) - (q11EdgeS001G017082P00LogY ^ 2))) = N3.frac (150939316973798077653200923187686559088972066800045093339259724986903555116814607310663177803491268546299659685702254634801127287059966390161482281) (75918692029331546264819561799701579985887677393583996290374242824551547534325634722702922668233264733164105472769282579919956707428603806990646544252020746878976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (75918692029331546264819561799701579985887677393583996290374242824551547534325634722702922668233264733164105472769282579919956707428603806990646544252020746878976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37959346014665773132409780899850789992943838696791998145187121412275773767162817361351461334116632366582052736384641289959978353714301903495323272126010373439488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (150939316973798077653200923187686559088972066800045093339259724986903555116814607310663177803491268546299659685702254634801127287059966390161482281 : Int) * (37959346014665773132409780899850789992943838696791998145187121412275773767162817361351461334116632366582052736384641289959978353714301903495323272126010373439488 : Int) = (150939316973798077653200923187686559088972066800045093339259724986903555116814607310663177803491268546299659685702254634801127287059966390161482281 : Int) * 1 * 75918692029331546264819561799701579985887677393583996290374242824551547534325634722702922668233264733164105472769282579919956707428603806990646544252020746878976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogP6) / ((1 : Rat) - (q11EdgeS001G017082P00LogY ^ 2)))) = N3.frac (150939316973798077653200923187686559088972066800045093339259724986903555116814607310663177803491268546299659685702254634801127287059966390161482281) (37959346014665773132409780899850789992943838696791998145187121412275773767162817361351461334116632366582052736384641289959978353714301903495323272126010373439488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G017082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G017082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G017082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G017082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((637555560869 : Int) * 1099511627776 - (1275111121737 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G017082P00LogUp - q11EdgeS001G017082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1275111121737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1275111121737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1275111121737 : Int) = (1 : Int) * 1099511627776 * (1275111121737 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G017082P00LogUp - q11EdgeS001G017082P00LogDown) / q11EdgeS001G017082P00LogDown) = N3.frac (1) (1275111121737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37959346014665773132409780899850789992943838696791998145187121412275773767162817361351461334116632366582052736384641289959978353714301903495323272126010373439488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((992883296977088079531794776587229213677774499983881103274295068908007973792202134944571160146276341892981483784287852849520123809922220072 : Int) * 37959346014665773132409780899850789992943838696791998145187121412275773767162817361351461334116632366582052736384641289959978353714301903495323272126010373439488 - (150939316973798077653200923187686559088972066800045093339259724986903555116814607310663177803491268546299659685702254634801127287059966390161482281 : Int) * 6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815) * (6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520 : Int) = (928014593960358271909500012590122626037273667684524726841357381252621861196528534280103713035008507177475663541548068038998002425961860119748093700928901740395411 : Int) * 6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815 * 37959346014665773132409780899850789992943838696791998145187121412275773767162817361351461334116632366582052736384641289959978353714301903495323272126010373439488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogP6) / ((1 : Rat) - (q11EdgeS001G017082P00LogY ^ 2))))) = N3.frac (928014593960358271909500012590122626037273667684524726841357381252621861196528534280103713035008507177475663541548068038998002425961860119748093700928901740395411) (6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G017082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (597314080469117409405480751845872912295888269898479432483279708197164790304361807310389625561642107056239957952829915317859309040342313201592287054137393152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((928014593960358271909500012590122626037273667684524726841357381252621861196528534280103713035008507177475663541548068038998002425961860119748093700928901740395411 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520) * (597314080469117409405480751845872912295888269898479432483279708197164790304361807310389625561642107056239957952829915317859309040342313201592287054137393152000000000000000000000 : Int) = (916555509922866887538913486654611075194210570526529217133136850911191231842069668633542512715784603794175820608637650165615479435967684281791079067796411134730031745752784996643 : Int) * 6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogP6) / ((1 : Rat) - (q11EdgeS001G017082P00LogY ^ 2))))) + ((q11EdgeS001G017082P00LogK : Rat) * L2.lo)) = N3.frac (916555509922866887538913486654611075194210570526529217133136850911191231842069668633542512715784603794175820608637650165615479435967684281791079067796411134730031745752784996643) (597314080469117409405480751845872912295888269898479432483279708197164790304361807310389625561642107056239957952829915317859309040342313201592287054137393152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37959346014665773132409780899850789992943838696791998145187121412275773767162817361351461334116632366582052736384641289959978353714301903495323272126010373439488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((992883296977088079531794776587229213677774499983881103274295068908007973792202134944571160146276341892981483784287852849520123809922220072 : Int) * 37959346014665773132409780899850789992943838696791998145187121412275773767162817361351461334116632366582052736384641289959978353714301903495323272126010373439488 + (150939316973798077653200923187686559088972066800045093339259724986903555116814607310663177803491268546299659685702254634801127287059966390161482281 : Int) * 6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815) * (6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520 : Int) = (928014593960408081884101365955748182341925604249024087623401396133423816905774212453292261855421026026150815660168346926694284169991344491752823489837655029548141 : Int) * 6701099468827775942054206806880619089777674616685238200036244406296284245471690641817767620303673383817444987595330316504830985787756145815 * 37959346014665773132409780899850789992943838696791998145187121412275773767162817361351461334116632366582052736384641289959978353714301903495323272126010373439488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogP6) / ((1 : Rat) - (q11EdgeS001G017082P00LogY ^ 2))))) = N3.frac (928014593960408081884101365955748182341925604249024087623401396133423816905774212453292261855421026026150815660168346926694284169991344491752823489837655029548141) (6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1275111121737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((928014593960408081884101365955748182341925604249024087623401396133423816905774212453292261855421026026150815660168346926694284169991344491752823489837655029548141 : Int) * 1275111121737 + (1 : Int) * 6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520) * (6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520 : Int) = (928014593965320039740674510553514737528233503430562801289891838201925248498683947249344903545095532593989880879950590230118466679509096489186995810861387469653101 : Int) * 6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520 * 1275111121737 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogP6) / ((1 : Rat) - (q11EdgeS001G017082P00LogY ^ 2))))) + ((q11EdgeS001G017082P00LogUp - q11EdgeS001G017082P00LogDown) / q11EdgeS001G017082P00LogDown)) = N3.frac (928014593965320039740674510553514737528233503430562801289891838201925248498683947249344903545095532593989880879950590230118466679509096489186995810861387469653101) (6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G017082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (597314080469117409405480751845872912295888269898479432483279708197164790304361807310389625561642107056239957952829915317859309040342313201592287054137393152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((928014593965320039740674510553514737528233503430562801289891838201925248498683947249344903545095532593989880879950590230118466679509096489186995810861387469653101 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520) * (597314080469117409405480751845872912295888269898479432483279708197164790304361807310389625561642107056239957952829915317859309040342313201592287054137393152000000000000000000000 : Int) = (916555509923340078594564300915878910489378022713398727320877741768815738476788293038000768088142044279725766399754461047429724817948024094558650990733633172752182422461157439197 : Int) * 6263292092419852566847613848475380348835733384970679693955875033025502671581864864622991120129244340486038701503465812843396428362859814076728339900791711617515520 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogP6) / ((1 : Rat) - (q11EdgeS001G017082P00LogY ^ 2))))) + ((q11EdgeS001G017082P00LogUp - q11EdgeS001G017082P00LogDown) / q11EdgeS001G017082P00LogDown)) + ((q11EdgeS001G017082P00LogK : Rat) * L2.hi)) = N3.frac (916555509923340078594564300915878910489378022713398727320877741768815738476788293038000768088142044279725766399754461047429724817948024094558650990733633172752182422461157439197) (597314080469117409405480751845872912295888269898479432483279708197164790304361807310389625561642107056239957952829915317859309040342313201592287054137393152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (597314080469117409405480751845872912295888269898479432483279708197164790304361807310389625561642107056239957952829915317859309040342313201592287054137393152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1687158353727 : Int) * 597314080469117409405480751845872912295888269898479432483279708197164790304361807310389625561642107056239957952829915317859309040342313201592287054137393152000000000000000000000 ≤ (916555509922866887538913486654611075194210570526529217133136850911191231842069668633542512715784603794175820608637650165615479435967684281791079067796411134730031745752784996643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120159405255527158781916834590090377880980192618807118741005399056386226891903423909453066964184523371528730839180017237817536667897121269093913718264973580799606144295625555968 rfl
  have hInt114 : (916555509922866887538913486654611075194210570526529217133136850911191231842069668633542512715784603794175820608637650165615479435967684281791079067796411134730031745752784996643 : Int) * 1099511627776 < ((1687158353727 : Int)+1) * 597314080469117409405480751845872912295888269898479432483279708197164790304361807310389625561642107056239957952829915317859309040342313201592287054137393152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477154675213590250623563917255782534414908077279672313742274309140778563412458383400936558597457583684711227113649898080041772372445191932498373335872419571200393855704374444031 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogP6) / ((1 : Rat) - (q11EdgeS001G017082P00LogY ^ 2))))) + ((q11EdgeS001G017082P00LogK : Rat) * L2.lo))) = N3.frac (1687158353727) 1099511627776 := root129_rdn_cert (1687158353727 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (597314080469117409405480751845872912295888269898479432483279708197164790304361807310389625561642107056239957952829915317859309040342313201592287054137393152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1687158353729 : Int)-1) * 597314080469117409405480751845872912295888269898479432483279708197164790304361807310389625561642107056239957952829915317859309040342313201592287054137393152000000000000000000000 < (916555509923340078594564300915878910489378022713398727320877741768815738476788293038000768088142044279725766399754461047429724817948024094558650990733633172752182422461157439197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43124392634080340842868617645648246064638002947129953240803641387607991276996572500889824174607119654693586507880997926252553593246880603361060749402634520762120104505216335871 rfl
  have hInt118 : (916555509923340078594564300915878910489378022713398727320877741768815738476788293038000768088142044279725766399754461047429724817948024094558650990733633172752182422461157439197 : Int) * 1099511627776 ≤ (1687158353729 : Int) * 597314080469117409405480751845872912295888269898479432483279708197164790304361807310389625561642107056239957952829915317859309040342313201592287054137393152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 554189687835037068562612134200224666231250266951349479242476066809556799027365234809499801387034987401546371444948917391606755447095432598231226304734758631237879895494783664128 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogP6) / ((1 : Rat) - (q11EdgeS001G017082P00LogY ^ 2))))) + ((q11EdgeS001G017082P00LogUp - q11EdgeS001G017082P00LogDown) / q11EdgeS001G017082P00LogDown)) + ((q11EdgeS001G017082P00LogK : Rat) * L2.hi))) = N3.frac (1687158353729) 1099511627776 := root129_rup_cert (1687158353729 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G017082P00LogPositive.lo = N3.frac (1687158353727) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G017082P00LogPositive.hi = N3.frac (1687158353729) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1687158353727 : Int) * 1099511627776 = (1687158353727 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogP6) / ((1 : Rat) - (q11EdgeS001G017082P00LogY ^ 2))))) + ((q11EdgeS001G017082P00LogK : Rat) * L2.lo))) = q11EdgeS001G017082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1687158353729 : Int) * 1099511627776 = (1687158353729 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P00LogY * q11EdgeS001G017082P00LogP6) / ((1 : Rat) - (q11EdgeS001G017082P00LogY ^ 2))))) + ((q11EdgeS001G017082P00LogUp - q11EdgeS001G017082P00LogDown) / q11EdgeS001G017082P00LogDown)) + ((q11EdgeS001G017082P00LogK : Rat) * L2.hi))) = q11EdgeS001G017082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G017082P00LogValue : QI := ⟨((1687158353727 : Rat) / 1099511627776), ((1687158353729 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082P00LogValue_exact : logI q11EdgeS001G017082P00LogArgument = q11EdgeS001G017082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082P00LogArgument q11EdgeS001G017082P00LogK q11EdgeS001G017082P00LogPositive q11EdgeS001G017082P00LogValue q11EdgeS001G017082P00LogK_exact q11EdgeS001G017082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P00LogArgument = N3.frac (7276426756316846927544424857688576165583521) (1568591884041326121709456102087488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt7 : (0 : Int) * 1568591884041326121709456102087488025000000 < (7276426756316846927544424857688576165583521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7276426756316846927544424857688576165583520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P00LogPositive.lo = N3.frac (1687158353727) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G017082P00LogPositive.hi = N3.frac (1687158353729) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G017082P00LogValue.lo = N3.frac (1687158353727) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G017082P00LogValue.hi = N3.frac (1687158353729) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1687158353727 : Int) * 1099511627776 = (1687158353727 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G017082P00LogPositive.lo = q11EdgeS001G017082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1687158353729 : Int) * 1099511627776 = (1687158353729 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G017082P00LogPositive.hi = q11EdgeS001G017082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082P00AtanMagnitude : Rat := ((2694525759872156469039 : Rat) / 126323733725000000000)
def q11EdgeS001G017082P00AtanReduced : Rat := ((126323733725000000000 : Rat) / 2694525759872156469039)
def q11EdgeS001G017082P00AtanRatio : Rat := ((126323733725000000000 : Rat) / 2694525759872156469039)
def q11EdgeS001G017082P00AtanDown : Rat := ((25773443357 : Rat) / 549755813888)
def q11EdgeS001G017082P00AtanUp : Rat := ((51546886715 : Rat) / 1099511627776)
def q11EdgeS001G017082P00AtanIndex : Nat := 0
theorem q11EdgeS001G017082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082P00AtanArgument = q11EdgeS001G017082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082P00AtanArgument = N3.frac (2694525759872156469039) (126323733725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (0 : Int) * 126323733725000000000 ≤ (2694525759872156469039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694525759872156469039 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082P00AtanMagnitude = N3.frac (2694525759872156469039) (126323733725000000000) := rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2694525759872156469039 : Int) * 126323733725000000000 = (2694525759872156469039 : Int) * 126323733725000000000 := rfl
  have hBridge11 : q11EdgeS001G017082P00AtanArgument = q11EdgeS001G017082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082P00AtanMagnitude = q11EdgeS001G017082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G017082P00AtanMagnitude = N3.frac (2694525759872156469039) (126323733725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (1 : Int) * 126323733725000000000 < (2694525759872156469039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2568202026147156469038 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2694525759872156469039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2694525759872156469039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 126323733725000000000 * (2694525759872156469039 : Int) = (126323733725000000000 : Int) * 1 * (2694525759872156469039 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082P00AtanMagnitude) = N3.frac (126323733725000000000) (2694525759872156469039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082P00AtanReduced = N3.frac (126323733725000000000) (2694525759872156469039) := rfl
  have hInt14 : (2694525759872156469039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2694525759872156469039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (126323733725000000000 : Int) * 2694525759872156469039 = (126323733725000000000 : Int) * 2694525759872156469039 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082P00AtanMagnitude) = q11EdgeS001G017082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082P00AtanIndex_exact : atIdx q11EdgeS001G017082P00AtanReduced = q11EdgeS001G017082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G017082P00AtanReduced = N3.frac (126323733725000000000) (2694525759872156469039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2694525759872156469039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2694525759872156469038 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (126323733725000000000 : Int) * 8 < (1 : Int) * 2694525759872156469039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1683935890072156469038 rfl
  have hBridge13 : q11EdgeS001G017082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082P00AtanIndex]
theorem q11EdgeS001G017082P00AtanRatio_exact : (q11EdgeS001G017082P00AtanReduced - (q11EdgeS001G017082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082P00AtanReduced * ((q11EdgeS001G017082P00AtanIndex : Rat) / 4)) = q11EdgeS001G017082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G017082P00AtanReduced = N3.frac (126323733725000000000) (2694525759872156469039) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2694525759872156469039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2694525759872156469039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((126323733725000000000 : Int) * 1 - (0 : Int) * 2694525759872156469039) * (2694525759872156469039 : Int) = (126323733725000000000 : Int) * 2694525759872156469039 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082P00AtanReduced - ((q11EdgeS001G017082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (126323733725000000000) (2694525759872156469039) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2694525759872156469039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126323733725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2694525759872156469039 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082P00AtanReduced * ((q11EdgeS001G017082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082P00AtanReduced * ((q11EdgeS001G017082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2694525759872156469039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2694525759872156469039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (126323733725000000000 : Int) * 1 * (2694525759872156469039 : Int) = (126323733725000000000 : Int) * 2694525759872156469039 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P00AtanReduced - ((q11EdgeS001G017082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P00AtanReduced * ((q11EdgeS001G017082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (126323733725000000000) (2694525759872156469039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082P00AtanRatio = N3.frac (126323733725000000000) (2694525759872156469039) := rfl
  have hInt35 : (2694525759872156469039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2694525759872156469039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (126323733725000000000 : Int) * 2694525759872156469039 = (126323733725000000000 : Int) * 2694525759872156469039 := rfl
  have hBridge38 : ((q11EdgeS001G017082P00AtanReduced - ((q11EdgeS001G017082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P00AtanReduced * ((q11EdgeS001G017082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082P00AtanDown_exact : rdn q11EdgeS001G017082P00AtanRatio = q11EdgeS001G017082P00AtanDown := by
  have hBridge1 : q11EdgeS001G017082P00AtanRatio = N3.frac (126323733725000000000) (2694525759872156469039) := rfl
  have hInt2 : 0 < (2694525759872156469039 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51546886714 : Int) * 2694525759872156469039 ≤ (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2631921313164418552154 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 < ((51546886714 : Int)+1) * 2694525759872156469039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62604446707737916884 rfl
  have hBridge5 : (rdn q11EdgeS001G017082P00AtanRatio) = N3.frac (51546886714) 1099511627776 := root129_rdn_cert (51546886714 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51546886714 : Int) * 549755813888 = (25773443357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082P00AtanRatio) = q11EdgeS001G017082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082P00AtanUp_exact : rup q11EdgeS001G017082P00AtanRatio = q11EdgeS001G017082P00AtanUp := by
  have hBridge1 : q11EdgeS001G017082P00AtanRatio = N3.frac (126323733725000000000) (2694525759872156469039) := rfl
  have hInt2 : 0 < (2694525759872156469039 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51546886715 : Int)-1) * 2694525759872156469039 < (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2631921313164418552153 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 ≤ (51546886715 : Int) * 2694525759872156469039 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62604446707737916885 rfl
  have hBridge5 : (rup q11EdgeS001G017082P00AtanRatio) = N3.frac (51546886715) 1099511627776 := root129_rup_cert (51546886715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P00AtanUp = N3.frac (51546886715) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51546886715 : Int) * 1099511627776 = (51546886715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082P00AtanRatio) = q11EdgeS001G017082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082P00AtanH0 : Rat := ((8731395767235778692004764098053317993091004991993642941218928468188428010338893355687663419261169594975792812065113248077 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G017082P00AtanH1 : Rat := ((9624284094718478238062600872598153809829850240087266959190210907646451902622162211619448791255067 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G017082P00AtanH2 : Rat := ((19101657002244002352415179453876850511957243912143870701435374323245883837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G017082P00AtanH3 : Rat := ((9027610397939660657956937779435048086770473448815 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G017082P00AtanH4 : Rat := ((3318567570497941843576943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G017082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P00AtanP1 : Rat := ((664270382476487429449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G017082P00AtanP2 : Rat := ((441255141035458897783610829458915752443601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G017082P00AtanP3 : Rat := ((293112721305340685459159885389018387751805760162087080839005849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G017082P00AtanP4 : Rat := ((194706099490222722883680901516070209097026958445922239973775578551334477202685847201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G017082P00AtanP5 : Rat := ((129337495178875262239160328551518918330269193648021203547828001547810398376336563477117972273497281622249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G017082P00AtanP6 : Rat := ((85915067391022319387111910957516259375166250387085953714355084022412367977720238778285656142063807678690897038592654656210801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G017082P00AtanH6_exact : hsum (-q11EdgeS001G017082P00AtanDown ^ 2) 6 0 = q11EdgeS001G017082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773443357 : Int) * (25773443357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00AtanDown ^ 2) = (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) := pow_two q11EdgeS001G017082P00AtanDown
  have hBridge8 : (q11EdgeS001G017082P00AtanDown ^ 2) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P00AtanDown ^ 2)) = N3.frac (-664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082P00AtanH5_exact : hsum (-q11EdgeS001G017082P00AtanDown ^ 2) 5 1 = q11EdgeS001G017082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773443357 : Int) * (25773443357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00AtanDown ^ 2) = (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) := pow_two q11EdgeS001G017082P00AtanDown
  have hBridge8 : (q11EdgeS001G017082P00AtanDown ^ 2) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P00AtanDown ^ 2)) = N3.frac (-664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-664270382476487429449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH6)) = q11EdgeS001G017082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P00AtanDown ^ 2) 5 0 q11EdgeS001G017082P00AtanH6 q11EdgeS001G017082P00AtanH5 q11EdgeS001G017082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_17c1ea8e52b30363 : q11EdgeS001G017082P00AtanH4 = N3.frac (3318567570497941843576943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanH4_exact : hsum (-q11EdgeS001G017082P00AtanDown ^ 2) 4 2 = q11EdgeS001G017082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773443357 : Int) * (25773443357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00AtanDown ^ 2) = (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) := pow_two q11EdgeS001G017082P00AtanDown
  have hBridge8 : (q11EdgeS001G017082P00AtanDown ^ 2) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P00AtanDown ^ 2)) = N3.frac (-664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P00AtanH4 = N3.frac (3318567570497941843576943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_17c1ea8e52b30363
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-664270382476487429449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-664270382476487429449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH5) = N3.frac (-664270382476487429449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-664270382476487429449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318567570497941843576943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH5)) = N3.frac (3318567570497941843576943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318567570497941843576943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318567570497941843576943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH5)) = q11EdgeS001G017082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P00AtanDown ^ 2) 4 1 q11EdgeS001G017082P00AtanH5 q11EdgeS001G017082P00AtanH4 q11EdgeS001G017082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4a64ddce19a20276 : q11EdgeS001G017082P00AtanH3 = N3.frac (9027610397939660657956937779435048086770473448815) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanH3_exact : hsum (-q11EdgeS001G017082P00AtanDown ^ 2) 3 3 = q11EdgeS001G017082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773443357 : Int) * (25773443357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00AtanDown ^ 2) = (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) := pow_two q11EdgeS001G017082P00AtanDown
  have hBridge8 : (q11EdgeS001G017082P00AtanDown ^ 2) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P00AtanDown ^ 2)) = N3.frac (-664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P00AtanH3 = N3.frac (9027610397939660657956937779435048086770473448815) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a64ddce19a20276
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P00AtanH4 = N3.frac (3318567570497941843576943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_17c1ea8e52b30363
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-664270382476487429449 : Int) * (3318567570497941843576943 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2204426149328735489766017570993299621515594407 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH4) = N3.frac (-2204426149328735489766017570993299621515594407) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2204426149328735489766017570993299621515594407 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9027610397939660657956937779435048086770473448815 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH4)) = N3.frac (9027610397939660657956937779435048086770473448815) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9027610397939660657956937779435048086770473448815 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9027610397939660657956937779435048086770473448815 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH4)) = q11EdgeS001G017082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P00AtanDown ^ 2) 3 2 q11EdgeS001G017082P00AtanH4 q11EdgeS001G017082P00AtanH3 q11EdgeS001G017082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_848c64b316facca8 : q11EdgeS001G017082P00AtanH2 = N3.frac (19101657002244002352415179453876850511957243912143870701435374323245883837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanH2_exact : hsum (-q11EdgeS001G017082P00AtanDown ^ 2) 2 4 = q11EdgeS001G017082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773443357 : Int) * (25773443357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00AtanDown ^ 2) = (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) := pow_two q11EdgeS001G017082P00AtanDown
  have hBridge8 : (q11EdgeS001G017082P00AtanDown ^ 2) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P00AtanDown ^ 2)) = N3.frac (-664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P00AtanH2 = N3.frac (19101657002244002352415179453876850511957243912143870701435374323245883837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_848c64b316facca8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P00AtanH3 = N3.frac (9027610397939660657956937779435048086770473448815) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a64ddce19a20276
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-664270382476487429449 : Int) * (9027610397939660657956937779435048086770473448815 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5996774211888093270792759271012808447446031742488165895028565025152935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH3) = N3.frac (-5996774211888093270792759271012808447446031742488165895028565025152935) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5996774211888093270792759271012808447446031742488165895028565025152935 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19101657002244002352415179453876850511957243912143870701435374323245883837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH3)) = N3.frac (19101657002244002352415179453876850511957243912143870701435374323245883837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19101657002244002352415179453876850511957243912143870701435374323245883837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19101657002244002352415179453876850511957243912143870701435374323245883837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH3)) = q11EdgeS001G017082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P00AtanDown ^ 2) 2 3 q11EdgeS001G017082P00AtanH3 q11EdgeS001G017082P00AtanH2 q11EdgeS001G017082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34c5bd6c61f02e93 : q11EdgeS001G017082P00AtanH1 = N3.frac (9624284094718478238062600872598153809829850240087266959190210907646451902622162211619448791255067) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanH1_exact : hsum (-q11EdgeS001G017082P00AtanDown ^ 2) 1 5 = q11EdgeS001G017082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773443357 : Int) * (25773443357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00AtanDown ^ 2) = (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) := pow_two q11EdgeS001G017082P00AtanDown
  have hBridge8 : (q11EdgeS001G017082P00AtanDown ^ 2) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P00AtanDown ^ 2)) = N3.frac (-664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P00AtanH1 = N3.frac (9624284094718478238062600872598153809829850240087266959190210907646451902622162211619448791255067) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34c5bd6c61f02e93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P00AtanH2 = N3.frac (19101657002244002352415179453876850511957243912143870701435374323245883837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_848c64b316facca8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-664270382476487429449 : Int) * (19101657002244002352415179453876850511957243912143870701435374323245883837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-12688665002815297743063465784005144725320554139037530219293221395203500802212144929462186915813 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH2) = N3.frac (-12688665002815297743063465784005144725320554139037530219293221395203500802212144929462186915813) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-12688665002815297743063465784005144725320554139037530219293221395203500802212144929462186915813 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9624284094718478238062600872598153809829850240087266959190210907646451902622162211619448791255067 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH2)) = N3.frac (9624284094718478238062600872598153809829850240087266959190210907646451902622162211619448791255067) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9624284094718478238062600872598153809829850240087266959190210907646451902622162211619448791255067 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9624284094718478238062600872598153809829850240087266959190210907646451902622162211619448791255067 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH2)) = q11EdgeS001G017082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P00AtanDown ^ 2) 1 4 q11EdgeS001G017082P00AtanH2 q11EdgeS001G017082P00AtanH1 q11EdgeS001G017082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_52657f11cc820873 : q11EdgeS001G017082P00AtanH0 = N3.frac (8731395767235778692004764098053317993091004991993642941218928468188428010338893355687663419261169594975792812065113248077) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanH0_exact : hsum (-q11EdgeS001G017082P00AtanDown ^ 2) 0 6 = q11EdgeS001G017082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773443357 : Int) * (25773443357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P00AtanDown ^ 2) = (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) := pow_two q11EdgeS001G017082P00AtanDown
  have hBridge8 : (q11EdgeS001G017082P00AtanDown ^ 2) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P00AtanDown ^ 2)) = N3.frac (-664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P00AtanH0 = N3.frac (8731395767235778692004764098053317993091004991993642941218928468188428010338893355687663419261169594975792812065113248077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_52657f11cc820873
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P00AtanH1 = N3.frac (9624284094718478238062600872598153809829850240087266959190210907646451902622162211619448791255067) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34c5bd6c61f02e93
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-664270382476487429449 : Int) * (9624284094718478238062600872598153809829850240087266959190210907646451902622162211619448791255067 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6393126876661018110235834554529804323477988624774511865285077137103249708328069499564265422109297529485011065326268083 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH1) = N3.frac (-6393126876661018110235834554529804323477988624774511865285077137103249708328069499564265422109297529485011065326268083) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6393126876661018110235834554529804323477988624774511865285077137103249708328069499564265422109297529485011065326268083 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8731395767235778692004764098053317993091004991993642941218928468188428010338893355687663419261169594975792812065113248077 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH1)) = N3.frac (8731395767235778692004764098053317993091004991993642941218928468188428010338893355687663419261169594975792812065113248077) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8731395767235778692004764098053317993091004991993642941218928468188428010338893355687663419261169594975792812065113248077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8731395767235778692004764098053317993091004991993642941218928468188428010338893355687663419261169594975792812065113248077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P00AtanDown ^ 2)) * q11EdgeS001G017082P00AtanH1)) = q11EdgeS001G017082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P00AtanDown ^ 2) 0 5 q11EdgeS001G017082P00AtanH1 q11EdgeS001G017082P00AtanH0 q11EdgeS001G017082P00AtanH1_exact hBridge33
theorem q11EdgeS001G017082P00AtanP0_exact : (q11EdgeS001G017082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G017082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a621d7846e0123c5 : q11EdgeS001G017082P00AtanP1 = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanP1_exact : (q11EdgeS001G017082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G017082P00AtanP1 = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a621d7846e0123c5
  have hBridge2 : q11EdgeS001G017082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25773443357 : Int) * (25773443357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P00AtanDown ^ 2) = (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) := pow_two q11EdgeS001G017082P00AtanDown
  have hBridge10 : (q11EdgeS001G017082P00AtanDown ^ 2) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (664270382476487429449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P00AtanP0 * (q11EdgeS001G017082P00AtanDown ^ 2)) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (664270382476487429449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (664270382476487429449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P00AtanP0 * (q11EdgeS001G017082P00AtanDown ^ 2)) = q11EdgeS001G017082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P00AtanDown ^ 2) 0 q11EdgeS001G017082P00AtanP0 q11EdgeS001G017082P00AtanP1 q11EdgeS001G017082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ee7e29784542354 : q11EdgeS001G017082P00AtanP2 = N3.frac (441255141035458897783610829458915752443601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanP2_exact : (q11EdgeS001G017082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G017082P00AtanP2 = N3.frac (441255141035458897783610829458915752443601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ee7e29784542354
  have hBridge2 : q11EdgeS001G017082P00AtanP1 = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a621d7846e0123c5
  have hBridge3 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25773443357 : Int) * (25773443357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P00AtanDown ^ 2) = (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) := pow_two q11EdgeS001G017082P00AtanDown
  have hBridge10 : (q11EdgeS001G017082P00AtanDown ^ 2) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (664270382476487429449 : Int) * (664270382476487429449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (441255141035458897783610829458915752443601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P00AtanP1 * (q11EdgeS001G017082P00AtanDown ^ 2)) = N3.frac (441255141035458897783610829458915752443601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (441255141035458897783610829458915752443601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (441255141035458897783610829458915752443601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P00AtanP1 * (q11EdgeS001G017082P00AtanDown ^ 2)) = q11EdgeS001G017082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P00AtanDown ^ 2) 1 q11EdgeS001G017082P00AtanP1 q11EdgeS001G017082P00AtanP2 q11EdgeS001G017082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_96152301f54cfada : q11EdgeS001G017082P00AtanP3 = N3.frac (293112721305340685459159885389018387751805760162087080839005849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanP3_exact : (q11EdgeS001G017082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G017082P00AtanP3 = N3.frac (293112721305340685459159885389018387751805760162087080839005849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_96152301f54cfada
  have hBridge2 : q11EdgeS001G017082P00AtanP2 = N3.frac (441255141035458897783610829458915752443601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ee7e29784542354
  have hBridge3 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25773443357 : Int) * (25773443357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P00AtanDown ^ 2) = (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) := pow_two q11EdgeS001G017082P00AtanDown
  have hBridge10 : (q11EdgeS001G017082P00AtanDown ^ 2) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (441255141035458897783610829458915752443601 : Int) * (664270382476487429449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (293112721305340685459159885389018387751805760162087080839005849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P00AtanP2 * (q11EdgeS001G017082P00AtanDown ^ 2)) = N3.frac (293112721305340685459159885389018387751805760162087080839005849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (293112721305340685459159885389018387751805760162087080839005849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (293112721305340685459159885389018387751805760162087080839005849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P00AtanP2 * (q11EdgeS001G017082P00AtanDown ^ 2)) = q11EdgeS001G017082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P00AtanDown ^ 2) 2 q11EdgeS001G017082P00AtanP2 q11EdgeS001G017082P00AtanP3 q11EdgeS001G017082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7dcfd8f951a5126d : q11EdgeS001G017082P00AtanP4 = N3.frac (194706099490222722883680901516070209097026958445922239973775578551334477202685847201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanP4_exact : (q11EdgeS001G017082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G017082P00AtanP4 = N3.frac (194706099490222722883680901516070209097026958445922239973775578551334477202685847201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7dcfd8f951a5126d
  have hBridge2 : q11EdgeS001G017082P00AtanP3 = N3.frac (293112721305340685459159885389018387751805760162087080839005849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_96152301f54cfada
  have hBridge3 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25773443357 : Int) * (25773443357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P00AtanDown ^ 2) = (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) := pow_two q11EdgeS001G017082P00AtanDown
  have hBridge10 : (q11EdgeS001G017082P00AtanDown ^ 2) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (293112721305340685459159885389018387751805760162087080839005849 : Int) * (664270382476487429449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (194706099490222722883680901516070209097026958445922239973775578551334477202685847201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P00AtanP3 * (q11EdgeS001G017082P00AtanDown ^ 2)) = N3.frac (194706099490222722883680901516070209097026958445922239973775578551334477202685847201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194706099490222722883680901516070209097026958445922239973775578551334477202685847201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (194706099490222722883680901516070209097026958445922239973775578551334477202685847201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P00AtanP3 * (q11EdgeS001G017082P00AtanDown ^ 2)) = q11EdgeS001G017082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P00AtanDown ^ 2) 3 q11EdgeS001G017082P00AtanP3 q11EdgeS001G017082P00AtanP4 q11EdgeS001G017082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ef5d539711bbcf02 : q11EdgeS001G017082P00AtanP5 = N3.frac (129337495178875262239160328551518918330269193648021203547828001547810398376336563477117972273497281622249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanP5_exact : (q11EdgeS001G017082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G017082P00AtanP5 = N3.frac (129337495178875262239160328551518918330269193648021203547828001547810398376336563477117972273497281622249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ef5d539711bbcf02
  have hBridge2 : q11EdgeS001G017082P00AtanP4 = N3.frac (194706099490222722883680901516070209097026958445922239973775578551334477202685847201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7dcfd8f951a5126d
  have hBridge3 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25773443357 : Int) * (25773443357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P00AtanDown ^ 2) = (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) := pow_two q11EdgeS001G017082P00AtanDown
  have hBridge10 : (q11EdgeS001G017082P00AtanDown ^ 2) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194706099490222722883680901516070209097026958445922239973775578551334477202685847201 : Int) * (664270382476487429449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (129337495178875262239160328551518918330269193648021203547828001547810398376336563477117972273497281622249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P00AtanP4 * (q11EdgeS001G017082P00AtanDown ^ 2)) = N3.frac (129337495178875262239160328551518918330269193648021203547828001547810398376336563477117972273497281622249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129337495178875262239160328551518918330269193648021203547828001547810398376336563477117972273497281622249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (129337495178875262239160328551518918330269193648021203547828001547810398376336563477117972273497281622249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P00AtanP4 * (q11EdgeS001G017082P00AtanDown ^ 2)) = q11EdgeS001G017082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P00AtanDown ^ 2) 4 q11EdgeS001G017082P00AtanP4 q11EdgeS001G017082P00AtanP5 q11EdgeS001G017082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1c7f2e3a7cb75e75 : q11EdgeS001G017082P00AtanP6 = N3.frac (85915067391022319387111910957516259375166250387085953714355084022412367977720238778285656142063807678690897038592654656210801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanP6_exact : (q11EdgeS001G017082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G017082P00AtanP6 = N3.frac (85915067391022319387111910957516259375166250387085953714355084022412367977720238778285656142063807678690897038592654656210801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1c7f2e3a7cb75e75
  have hBridge2 : q11EdgeS001G017082P00AtanP5 = N3.frac (129337495178875262239160328551518918330269193648021203547828001547810398376336563477117972273497281622249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ef5d539711bbcf02
  have hBridge3 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25773443357 : Int) * (25773443357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664270382476487429449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P00AtanDown ^ 2) = (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanDown) := pow_two q11EdgeS001G017082P00AtanDown
  have hBridge10 : (q11EdgeS001G017082P00AtanDown ^ 2) = N3.frac (664270382476487429449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129337495178875262239160328551518918330269193648021203547828001547810398376336563477117972273497281622249 : Int) * (664270382476487429449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (85915067391022319387111910957516259375166250387085953714355084022412367977720238778285656142063807678690897038592654656210801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P00AtanP5 * (q11EdgeS001G017082P00AtanDown ^ 2)) = N3.frac (85915067391022319387111910957516259375166250387085953714355084022412367977720238778285656142063807678690897038592654656210801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85915067391022319387111910957516259375166250387085953714355084022412367977720238778285656142063807678690897038592654656210801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (85915067391022319387111910957516259375166250387085953714355084022412367977720238778285656142063807678690897038592654656210801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P00AtanP5 * (q11EdgeS001G017082P00AtanDown ^ 2)) = q11EdgeS001G017082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P00AtanDown ^ 2) 5 q11EdgeS001G017082P00AtanP5 q11EdgeS001G017082P00AtanP6 q11EdgeS001G017082P00AtanP5_exact hBridge19
def q11EdgeS001G017082P00AtanSeries : QI := ⟨((884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203 : Rat) / (45045 * 2 ^ 507)), ((884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G017082P00AtanShifted : QI := ⟨((884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203 : Rat) / (45045 * 2 ^ 507)), ((884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G017082P00AtanPositive : QI := ⟨((548598872701114520734201201965209126643568882475369141616866336380867720846665307738923263802347449794577561646041996886722056834167978217432197663668951845753873772757471 : Rat) / (859165191650390625 * 2 ^ 507)), ((548598872701441925532048204448315765569800272334556208758983815269928083047711301950019823567243263779917182695465973851681883156660776518304564003320097296140985388056097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G017082P00AtanValue : QI := ⟨((209449956809 : Rat) / 137438953472), ((837799827237 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a8bb707f1abd7aea : q11EdgeS001G017082P00AtanSeries.lo = N3.frac (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_086b569efa8da6da : q11EdgeS001G017082P00AtanSeries.hi = N3.frac (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanSeries_exact : atser q11EdgeS001G017082P00AtanRatio = q11EdgeS001G017082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082P00AtanRatio q11EdgeS001G017082P00AtanDown q11EdgeS001G017082P00AtanUp q11EdgeS001G017082P00AtanH0 q11EdgeS001G017082P00AtanP6 q11EdgeS001G017082P00AtanSeries
    q11EdgeS001G017082P00AtanDown_exact q11EdgeS001G017082P00AtanUp_exact q11EdgeS001G017082P00AtanH0_exact q11EdgeS001G017082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P00AtanDown = N3.frac (25773443357) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G017082P00AtanUp = N3.frac (51546886715) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082P00AtanH0 = N3.frac (8731395767235778692004764098053317993091004991993642941218928468188428010338893355687663419261169594975792812065113248077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_52657f11cc820873
  have hBridge7 : q11EdgeS001G017082P00AtanP6 = N3.frac (85915067391022319387111910957516259375166250387085953714355084022412367977720238778285656142063807678690897038592654656210801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1c7f2e3a7cb75e75
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25773443357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25773443357 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25773443357 : Int) * (8731395767235778692004764098053317993091004991993642941218928468188428010338893355687663419261169594975792812065113248077 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (225038134234400898582172336255324385260839934507352394849588933411089225727341678276879646920008697345679227827927942495102848674489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanH0) = N3.frac (225038134234400898582172336255324385260839934507352394849588933411089225727341678276879646920008697345679227827927942495102848674489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25773443357 : Int) * (85915067391022319387111910957516259375166250387085953714355084022412367977720238778285656142063807678690897038592654656210801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2214327122915351519046491792883572944412367566809639152347254515836620884570013212144660240143060692286481490735686827778111387825098957 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanP6) = N3.frac (2214327122915351519046491792883572944412367566809639152347254515836620884570013212144660240143060692286481490735686827778111387825098957) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2214327122915351519046491792883572944412367566809639152347254515836620884570013212144660240143060692286481490735686827778111387825098957 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2214327122915351519046491792883572944412367566809639152347254515836620884570013212144660240143060692286481490735686827778111387825098957 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanP6) / (13 : Rat)) = N3.frac (2214327122915351519046491792883572944412367566809639152347254515836620884570013212144660240143060692286481490735686827778111387825098957) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((225038134234400898582172336255324385260839934507352394849588933411089225727341678276879646920008697345679227827927942495102848674489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2214327122915351519046491792883572944412367566809639152347254515836620884570013212144660240143060692286481490735686827778111387825098957 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanH0) - ((q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanP6) / (13 : Rat))) = N3.frac (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((225038134234400898582172336255324385260839934507352394849588933411089225727341678276879646920008697345679227827927942495102848674489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2214327122915351519046491792883572944412367566809639152347254515836620884570013212144660240143060692286481490735686827778111387825098957 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (884176835340077660470405827248154736698153851473949431530481092324710108834101512602168839273554823808738630202261134281022492982206882475628942988804204213 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanH0) + ((q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanP6) / (13 : Rat))) = N3.frac (884176835340077660470405827248154736698153851473949431530481092324710108834101512602168839273554823808738630202261134281022492982206882475628942988804204213) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51546886715 : Int) * 549755813888 - (25773443357 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G017082P00AtanUp - q11EdgeS001G017082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((884176835340077660470405827248154736698153851473949431530481092324710108834101512602168839273554823808738630202261134281022492982206882475628942988804204213 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanH0) + ((q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P00AtanUp - q11EdgeS001G017082P00AtanDown)) = N3.frac (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082P00AtanSeries.lo = N3.frac (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8bb707f1abd7aea
  have hBridge52 : q11EdgeS001G017082P00AtanSeries.hi = N3.frac (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_086b569efa8da6da
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanH0) - ((q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanP6) / (13 : Rat))) = q11EdgeS001G017082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanH0) + ((q11EdgeS001G017082P00AtanDown * q11EdgeS001G017082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P00AtanUp - q11EdgeS001G017082P00AtanDown)) = q11EdgeS001G017082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_707669da2fb5e2ac : q11EdgeS001G017082P00AtanShifted.lo = N3.frac (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4510a00f0f2054e2 : q11EdgeS001G017082P00AtanShifted.hi = N3.frac (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanShifted_exact : atanS q11EdgeS001G017082P00AtanReduced = q11EdgeS001G017082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082P00AtanReduced q11EdgeS001G017082P00AtanRatio q11EdgeS001G017082P00AtanIndex q11EdgeS001G017082P00AtanSeries q11EdgeS001G017082P00AtanShifted
    q11EdgeS001G017082P00AtanIndex_exact q11EdgeS001G017082P00AtanRatio_exact q11EdgeS001G017082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P00AtanSeries.lo = N3.frac (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8bb707f1abd7aea
  have hBridge5 : q11EdgeS001G017082P00AtanSeries.hi = N3.frac (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_086b569efa8da6da
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082P00AtanSeries.lo) = N3.frac (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082P00AtanSeries.hi) = N3.frac (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082P00AtanShifted.lo = N3.frac (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_707669da2fb5e2ac
  have hBridge17 : q11EdgeS001G017082P00AtanShifted.hi = N3.frac (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4510a00f0f2054e2
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082P00AtanSeries.lo) = q11EdgeS001G017082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082P00AtanSeries.hi) = q11EdgeS001G017082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0567512d96c83524 : q11EdgeS001G017082P00AtanPositive.lo = N3.frac (548598872701114520734201201965209126643568882475369141616866336380867720846665307738923263802347449794577561646041996886722056834167978217432197663668951845753873772757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb3799e9c3e129e9 : q11EdgeS001G017082P00AtanPositive.hi = N3.frac (548598872701441925532048204448315765569800272334556208758983815269928083047711301950019823567243263779917182695465973851681883156660776518304564003320097296140985388056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G017082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P00AtanPositive_exact : atanP q11EdgeS001G017082P00AtanMagnitude = q11EdgeS001G017082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082P00AtanMagnitude q11EdgeS001G017082P00AtanReduced q11EdgeS001G017082P00AtanShifted q11EdgeS001G017082P00AtanPositive
    q11EdgeS001G017082P00AtanReduced_exact q11EdgeS001G017082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P00AtanMagnitude = N3.frac (2694525759872156469039) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (1 : Int) * 126323733725000000000 < (2694525759872156469039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2568202026147156469038 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082P00AtanShifted.lo = N3.frac (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_707669da2fb5e2ac
  have hBridge24 : q11EdgeS001G017082P00AtanShifted.hi = N3.frac (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4510a00f0f2054e2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (884176835357243085696111866074153765899329776308232342093999601295712394630772028956555599815341834112998273249245314470520022441230985754983623263660385973 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (548598872701114520734201201965209126643568882475369141616866336380867720846665307738923263802347449794577561646041996886722056834167978217432197663668951845753873772757471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P00AtanShifted.hi) = N3.frac (548598872701114520734201201965209126643568882475369141616866336380867720846665307738923263802347449794577561646041996886722056834167978217432197663668951845753873772757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (884176835340077645125118865444768709705965726790788926752773854333910783067627717854386109203363263646243166010850536735705762183897165973317025360868432203 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (548598872701441925532048204448315765569800272334556208758983815269928083047711301950019823567243263779917182695465973851681883156660776518304564003320097296140985388056097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P00AtanShifted.lo) = N3.frac (548598872701441925532048204448315765569800272334556208758983815269928083047711301950019823567243263779917182695465973851681883156660776518304564003320097296140985388056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082P00AtanPositive.lo = N3.frac (548598872701114520734201201965209126643568882475369141616866336380867720846665307738923263802347449794577561646041996886722056834167978217432197663668951845753873772757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0567512d96c83524
  have hBridge46 : q11EdgeS001G017082P00AtanPositive.hi = N3.frac (548598872701441925532048204448315765569800272334556208758983815269928083047711301950019823567243263779917182695465973851681883156660776518304564003320097296140985388056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb3799e9c3e129e9
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (548598872701114520734201201965209126643568882475369141616866336380867720846665307738923263802347449794577561646041996886722056834167978217432197663668951845753873772757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (548598872701114520734201201965209126643568882475369141616866336380867720846665307738923263802347449794577561646041996886722056834167978217432197663668951845753873772757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P00AtanShifted.hi) = q11EdgeS001G017082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (548598872701441925532048204448315765569800272334556208758983815269928083047711301950019823567243263779917182695465973851681883156660776518304564003320097296140985388056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (548598872701441925532048204448315765569800272334556208758983815269928083047711301950019823567243263779917182695465973851681883156660776518304564003320097296140985388056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P00AtanShifted.lo) = q11EdgeS001G017082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082P00AtanValue_exact : atanI q11EdgeS001G017082P00AtanArgument = q11EdgeS001G017082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082P00AtanArgument q11EdgeS001G017082P00AtanMagnitude q11EdgeS001G017082P00AtanPositive q11EdgeS001G017082P00AtanValue
    q11EdgeS001G017082P00AtanMagnitude_exact q11EdgeS001G017082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P00AtanArgument = N3.frac (2694525759872156469039) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (0 : Int) * 126323733725000000000 ≤ (2694525759872156469039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694525759872156469039 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P00AtanPositive.lo = N3.frac (548598872701114520734201201965209126643568882475369141616866336380867720846665307738923263802347449794577561646041996886722056834167978217432197663668951845753873772757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0567512d96c83524
  have hBridge10 : q11EdgeS001G017082P00AtanPositive.hi = N3.frac (548598872701441925532048204448315765569800272334556208758983815269928083047711301950019823567243263779917182695465973851681883156660776518304564003320097296140985388056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb3799e9c3e129e9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1675599654472 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (548598872701114520734201201965209126643568882475369141616866336380867720846665307738923263802347449794577561646041996886722056834167978217432197663668951845753873772757471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 297831562351699409412836411275590770854014990193512749139012852863258247566291737093655683173155641350082821591292154025224158441521719693550012295507025742201263275114496 rfl
  have hInt13 : (548598872701114520734201201965209126643568882475369141616866336380867720846665307738923263802347449794577561646041996886722056834167978217432197663668951845753873772757471 : Int) * 1099511627776 < ((1675599654472 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 62153496077699297947378749597454160326645754347526932116541003767333419570057299343641439162831548002606852936359074975289003963530544784201900607968174257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G017082P00AtanPositive.lo) = N3.frac (1675599654472) 1099511627776 := root129_rdn_cert (1675599654472 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1675599654474 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (548598872701441925532048204448315765569800272334556208758983815269928083047711301950019823567243263779917182695465973851681883156660776518304564003320097296140985388056097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 297831886144730622455515757575506088974985867169466608615533959024889845316994089670622858906440992236543406970147679315019577865891970142619925530101567210190240871350271 rfl
  have hInt17 : (548598872701441925532048204448315765569800272334556208758983815269928083047711301950019823567243263779917182695465973851681883156660776518304564003320097296140985388056097 : Int) * 1099511627776 ≤ (1675599654474 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 62153172284668084904699403297538842205674877371573072640019897605701821819354946766674263429546197116146267557503549685493584539160294335131987373373632789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G017082P00AtanPositive.hi) = N3.frac (1675599654474) 1099511627776 := root129_rup_cert (1675599654474 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082P00AtanValue.lo = N3.frac (209449956809) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G017082P00AtanValue.hi = N3.frac (837799827237) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1675599654472 : Int) * 137438953472 = (209449956809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082P00AtanPositive.lo) = q11EdgeS001G017082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1675599654474 : Int) * 549755813888 = (837799827237 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082P00AtanPositive.hi) = q11EdgeS001G017082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082P00 : EV := ⟨⟨((-23850978923 : Rat) / 68719476736), ((-95403915691 : Rat) / 274877906944)⟩, ⟨((1687158353727 : Rat) / 2199023255552), ((1687158353729 : Rat) / 2199023255552)⟩, ⟨((209449956809 : Rat) / 137438953472), ((837799827237 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G017082P00AtU_exact : edge q11EdgeS001G017082P00U q11EdgeS001G017082Y = q11EdgeS001G017082P00 := by
  refine q11Edge082_exact q11EdgeS001G017082P00U q11EdgeS001G017082Y q11EdgeS001G017082P00LogArgument q11EdgeS001G017082P00AtanArgument q11EdgeS001G017082P00LogValue q11EdgeS001G017082P00AtanValue q11EdgeS001G017082P00
    q11EdgeS001G017082P00LogArgument_exact q11EdgeS001G017082P00AtanArgument_exact q11EdgeS001G017082P00LogValue_exact q11EdgeS001G017082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P00U = N3.frac (2694525759872156469039) (1252434383128044805000) := rfl
  have hBridge5 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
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
  have hInt17 : 0 < (1252434383128044805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252434383128044804999 rfl
  have hInt18 : (0 : Int) * 1252434383128044805000 ≤ (2694525759872156469039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694525759872156469039 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082P00LogValue.lo = N3.frac (1687158353727) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G017082P00LogValue.hi = N3.frac (1687158353729) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1687158353727 : Int) * (2199023255552 : Int) = (1687158353727 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.lo) = N3.frac (1687158353727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1687158353729 : Int) * (2199023255552 : Int) = (1687158353729 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.hi) = N3.frac (1687158353729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082P00AtanValue.lo = N3.frac (209449956809) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G017082P00AtanValue.hi = N3.frac (837799827237) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1687158353727 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511864901825 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.lo) - (1 : Rat)) = N3.frac (-511864901825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110165293382059757934544840294400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2694525759872156469039 : Int) * (-511864901825 : Int) * (110165293382059757934544840294400 : Int) = (-55169326541675795823027455483847 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.lo) - (1 : Rat))) = N3.frac (-55169326541675795823027455483847) (110165293382059757934544840294400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537916471592088661789769728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (209449956809 : Int) * (537916471592088661789769728 : Int) = (82682814289540208386015625 : Int) * 250486876625608961 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082P00AtanValue.lo) = N3.frac (82682814289540208386015625) (537916471592088661789769728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110165293382059757934544840294400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537916471592088661789769728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110165293382059757934544840294400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-55169326541675795823027455483847 : Int) * 537916471592088661789769728 + (82682814289540208386015625 : Int) * 110165293382059757934544840294400) * (110165293382059757934544840294400 : Int) = (-38235886175177961145571455483847 : Int) * 110165293382059757934544840294400 * 537916471592088661789769728 := rfl
  have hBridge57 : ((q11EdgeS001G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P00AtanValue.lo)) = N3.frac (-38235886175177961145571455483847) (110165293382059757934544840294400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1687158353729 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511864901823 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.hi) - (1 : Rat)) = N3.frac (-511864901823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2694525759872156469039 : Int) * (-511864901823 : Int) * (2754132334551493948363621007360000 : Int) = (-1379233163536505844055942074158097 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1379233163536505844055942074158097) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (837799827237 : Int) * (2151665886368354647159078912 : Int) = (330731257158555595211953125 : Int) * 250486876625608961 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082P00AtanValue.hi) = N3.frac (330731257158555595211953125) (2151665886368354647159078912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1379233163536505844055942074158097 : Int) * 2151665886368354647159078912 + (330731257158555595211953125 : Int) * 2754132334551493948363621007360000) * (2754132334551493948363621007360000 : Int) = (-955897154373554682184642074158097 : Int) * 2754132334551493948363621007360000 * 2151665886368354647159078912 := rfl
  have hBridge77 : ((q11EdgeS001G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P00AtanValue.hi)) = N3.frac (-955897154373554682184642074158097) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110165293382059757934544840294400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-381615662768 : Int) * 110165293382059757934544840294400 ≤ (-38235886175177961145571455483847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98124019524823278596031594364928 rfl
  have hInt80 : (-38235886175177961145571455483847 : Int) * 1099511627776 < ((-381615662768 : Int)+1) * 110165293382059757934544840294400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12041273857236479338513245929471 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P00AtanValue.lo))) = N3.frac (-381615662768) 1099511627776 := root129_rdn_cert (-381615662768 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2754132334551493948363621007360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-381615662764 : Int)-1) * 2754132334551493948363621007360000 < (-955897154373554682184642074158097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 671605949487763193457205709897727 rfl
  have hInt84 : (-955897154373554682184642074158097 : Int) * 1099511627776 ≤ (-381615662764 : Int) * 2754132334551493948363621007360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2082526385063730754906415297462272 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P00AtanValue.hi))) = N3.frac (-381615662764) 1099511627776 := root129_rup_cert (-381615662764 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082P00.g.lo = N3.frac (-23850978923) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-381615662768 : Int) * 68719476736 = (-23850978923 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P00AtanValue.lo))) = q11EdgeS001G017082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082P00.g.hi = N3.frac (-95403915691) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-381615662764 : Int) * 274877906944 = (-95403915691 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P00AtanValue.hi))) = q11EdgeS001G017082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082P00.l.lo = N3.frac (1687158353727) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1687158353727 : Int) * 2199023255552 = (1687158353727 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.lo) = q11EdgeS001G017082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082P00.l.hi = N3.frac (1687158353729) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1687158353729 : Int) * 2199023255552 = (1687158353729 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P00LogValue.hi) = q11EdgeS001G017082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082P00.a.lo = N3.frac (209449956809) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (209449956809 : Int) * 137438953472 = (209449956809 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G017082P00AtanValue.lo = q11EdgeS001G017082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082P00.a.hi = N3.frac (837799827237) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (837799827237 : Int) * 549755813888 = (837799827237 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G017082P00AtanValue.hi = q11EdgeS001G017082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082P00_exact : edge (q11EdgeS001G017082X - pinnedEdge 0) q11EdgeS001G017082Y = q11EdgeS001G017082P00 := by
  rw [q11EdgeS001G017082P00U_exact]
  exact q11EdgeS001G017082P00AtU_exact

end Li2Lean.P0.Q11Data
end
