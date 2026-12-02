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
def q11EdgeS001G017082P08U : Rat := ((1442091376744111664039 : Rat) / 1252434383128044805000)
def q11EdgeS001G017082P08LogArgument : Rat := ((2095585224581952105912629623886889605793521 : Rat) / 1568591884041326121709456102087488025000000)
def q11EdgeS001G017082P08AtanArgument : Rat := ((206013053820587380577 : Rat) / 18046247675000000000)
theorem q11EdgeS001G017082P08U_exact : q11EdgeS001G017082X - pinnedEdge 8 = q11EdgeS001G017082P08U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 32 - (40 : Int) * 1252434383128044805000) * (1252434383128044805000 : Int) = (1442091376744111664039 : Int) * 1252434383128044805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G017082X - pinnedEdge 8) = N3.frac (1442091376744111664039) (1252434383128044805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082P08U = N3.frac (1442091376744111664039) (1252434383128044805000) := rfl
  have hInt9 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1442091376744111664039 : Int) * 1252434383128044805000 = (1442091376744111664039 : Int) * 1252434383128044805000 := rfl
  have hBridge12 : (q11EdgeS001G017082X - pinnedEdge 8) = q11EdgeS001G017082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082P08LogArgument_exact : q11EdgeS001G017082P08U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082P08LogArgument := by
  have hBridge1 : q11EdgeS001G017082P08U = N3.frac (1442091376744111664039) (1252434383128044805000) := rfl
  have hInt2 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1442091376744111664039 : Int) * (1442091376744111664039 : Int) * (1568591884041326121709456102087488025000000 : Int) = (2079627538879727403537004623886889605793521 : Int) * 1252434383128044805000 * 1252434383128044805000 := rfl
  have hBridge6 : (q11EdgeS001G017082P08U * q11EdgeS001G017082P08U) = N3.frac (2079627538879727403537004623886889605793521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08U ^ 2) = (q11EdgeS001G017082P08U * q11EdgeS001G017082P08U) := pow_two q11EdgeS001G017082P08U
  have hBridge8 : (q11EdgeS001G017082P08U ^ 2) = N3.frac (2079627538879727403537004623886889605793521) (1568591884041326121709456102087488025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2079627538879727403537004623886889605793521 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 1568591884041326121709456102087488025000000) * (1568591884041326121709456102087488025000000 : Int) = (2095585224581952105912629623886889605793521 : Int) * 1568591884041326121709456102087488025000000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082P08U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (2095585224581952105912629623886889605793521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082P08LogArgument = N3.frac (2095585224581952105912629623886889605793521) (1568591884041326121709456102087488025000000) := rfl
  have hInt23 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2095585224581952105912629623886889605793521 : Int) * 1568591884041326121709456102087488025000000 = (2095585224581952105912629623886889605793521 : Int) * 1568591884041326121709456102087488025000000 := rfl
  have hBridge26 : ((q11EdgeS001G017082P08U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082P08AtanArgument_exact : q11EdgeS001G017082P08U / q11EdgeS001G017082Y = q11EdgeS001G017082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G017082P08U = N3.frac (1442091376744111664039) (1252434383128044805000) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18046247675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1442091376744111664039 : Int) * 250486876625608961 * (18046247675000000000 : Int) = (206013053820587380577 : Int) * 1252434383128044805000 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082P08U / q11EdgeS001G017082Y) = N3.frac (206013053820587380577) (18046247675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082P08AtanArgument = N3.frac (206013053820587380577) (18046247675000000000) := rfl
  have hInt10 : (18046247675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (18046247675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (206013053820587380577 : Int) * 18046247675000000000 = (206013053820587380577 : Int) * 18046247675000000000 := rfl
  have hBridge13 : (q11EdgeS001G017082P08U / q11EdgeS001G017082Y) = q11EdgeS001G017082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082P08LogK : Int := 1
def q11EdgeS001G017082P08LogDown : Rat := ((367227502715 : Rat) / 549755813888)
def q11EdgeS001G017082P08LogUp : Rat := ((734455005431 : Rat) / 1099511627776)
def q11EdgeS001G017082P08LogY : Rat := ((-182528311173 : Rat) / 916983316603)
theorem q11EdgeS001G017082P08LogK_exact : logRed q11EdgeS001G017082P08LogArgument = q11EdgeS001G017082P08LogK := by
  have hBridge1 : q11EdgeS001G017082P08LogArgument = N3.frac (2095585224581952105912629623886889605793521) (1568591884041326121709456102087488025000000) := rfl
  have hInt2 : (1568591884041326121709456102087488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (504645490071908523682546759783836228948881 : Int) * 2095585224581952105912629623886889605793521 + (-674189152325582275186153643543110692524550 : Int) * 1568591884041326121709456102087488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082P08LogArgument.num = (2095585224581952105912629623886889605793521 : Int) ∧ q11EdgeS001G017082P08LogArgument.den = (1568591884041326121709456102087488025000000 : Nat) := N3.canonical hInt2 (504645490071908523682546759783836228948881) (-674189152325582275186153643543110692524550) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2095585224581952105912629623886889605793521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2095585224581952105912629623886889605793521 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2095585224581952105912629623886889605793521 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1568591884041326121709456102087488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1568591884041326121709456102087488025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1568591884041326121709456102087488025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2095585224581952105912629623886889605793521 : Int) * 1 * (1568591884041326121709456102087488025000000 : Int) = (2095585224581952105912629623886889605793521 : Int) * 1568591884041326121709456102087488025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082P08LogArgument / pow2z (0 : Int)) = N3.frac (2095585224581952105912629623886889605793521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt41 : (4 : Int) * 1568591884041326121709456102087488025000000 < (2095585224581952105912629623886889605793521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12388137580551830900064463310716717380562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G017082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G017082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2095585224581952105912629623886889605793521 : Int) - (Nat.log2 1568591884041326121709456102087488025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G017082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G017082P08LogDown_exact : rdn (q11EdgeS001G017082P08LogArgument / pow2z q11EdgeS001G017082P08LogK) = q11EdgeS001G017082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G017082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P08LogArgument = N3.frac (2095585224581952105912629623886889605793521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3137183768082652243418912204174976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2095585224581952105912629623886889605793521 : Int) * 1 * (3137183768082652243418912204174976050000000 : Int) = (2095585224581952105912629623886889605793521 : Int) * 1568591884041326121709456102087488025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P08LogArgument / pow2z q11EdgeS001G017082P08LogK) = N3.frac (2095585224581952105912629623886889605793521) (3137183768082652243418912204174976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3137183768082652243418912204174976050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734455005430 : Int) * 3137183768082652243418912204174976050000000 ≤ (2095585224581952105912629623886889605793521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1384474954627707114447339098779283364439296 rfl
  have hInt18 : (2095585224581952105912629623886889605793521 : Int) * 1099511627776 < ((734455005430 : Int)+1) * 3137183768082652243418912204174976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1752708813454945128971573105395692685560703 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082P08LogArgument / pow2z q11EdgeS001G017082P08LogK)) = N3.frac (734455005430) 1099511627776 := root129_rdn_cert (734455005430 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P08LogDown = N3.frac (367227502715) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734455005430 : Int) * 549755813888 = (367227502715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082P08LogArgument / pow2z q11EdgeS001G017082P08LogK)) = q11EdgeS001G017082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P08LogUp_exact : rup (q11EdgeS001G017082P08LogArgument / pow2z q11EdgeS001G017082P08LogK) = q11EdgeS001G017082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G017082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P08LogArgument = N3.frac (2095585224581952105912629623886889605793521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3137183768082652243418912204174976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2095585224581952105912629623886889605793521 : Int) * 1 * (3137183768082652243418912204174976050000000 : Int) = (2095585224581952105912629623886889605793521 : Int) * 1568591884041326121709456102087488025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P08LogArgument / pow2z q11EdgeS001G017082P08LogK) = N3.frac (2095585224581952105912629623886889605793521) (3137183768082652243418912204174976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3137183768082652243418912204174976050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734455005431 : Int)-1) * 3137183768082652243418912204174976050000000 < (2095585224581952105912629623886889605793521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1384474954627707114447339098779283364439295 rfl
  have hInt18 : (2095585224581952105912629623886889605793521 : Int) * 1099511627776 ≤ (734455005431 : Int) * 3137183768082652243418912204174976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1752708813454945128971573105395692685560704 rfl
  have hBridge19 : (rup (q11EdgeS001G017082P08LogArgument / pow2z q11EdgeS001G017082P08LogK)) = N3.frac (734455005431) 1099511627776 := root129_rup_cert (734455005431 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P08LogUp = N3.frac (734455005431) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734455005431 : Int) * 1099511627776 = (734455005431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082P08LogArgument / pow2z q11EdgeS001G017082P08LogK)) = q11EdgeS001G017082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P08LogY_exact : logCoordinate q11EdgeS001G017082P08LogDown = q11EdgeS001G017082P08LogY := by
  have hBridge1 : q11EdgeS001G017082P08LogDown = N3.frac (367227502715) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367227502715 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182528311173 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082P08LogDown - (1 : Rat)) = N3.frac (-182528311173) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367227502715 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (916983316603 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082P08LogDown + (1 : Rat)) = N3.frac (916983316603) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182528311173 : Int) * 549755813888 * (916983316603 : Int) = (-182528311173 : Int) * 549755813888 * (916983316603 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082P08LogDown - (1 : Rat)) / (q11EdgeS001G017082P08LogDown + (1 : Rat))) = N3.frac (-182528311173) (916983316603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082P08LogDown = ((q11EdgeS001G017082P08LogDown - (1 : Rat)) / (q11EdgeS001G017082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082P08LogDown = N3.frac (-182528311173) (916983316603) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt23 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182528311173 : Int) * 916983316603 = (-182528311173 : Int) * 916983316603 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082P08LogDown = q11EdgeS001G017082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082P08LogH0 : Rat := ((164025701509349011019123759101975074403839209622680153551935006412973661281560145800559632987169507220542461275080166506668 : Rat) / 161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865)
def q11EdgeS001G017082P08LogH1 : Rat := ((197174335492430852971337124359708546772194976134053626309317970991575126110659634605774920763989121 : Rat) / 577395584620855366022220601767921654324530855864326496496158241688165254776399931428650552483985955)
def q11EdgeS001G017082P08LogH2 : Rat := ((47115080036898954281142624819009309323750370568433079024007885189321279328 : Rat) / 228891326058430571731286114391842575660316012752117638249077960622586358665)
def q11EdgeS001G017082P08LogH3 : Rat := ((8024921222288757914429153602981446121427110864711 : Rat) / 54442299740677048407203643731763067581690223331837)
def q11EdgeS001G017082P08LogH4 : Rat := ((9549291691627622739779060 : Rat) / 83244981889895535810501291)
def q11EdgeS001G017082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P08LogP1 : Rat := ((33316584379667516635929 : Rat) / 840858402928237735459609)
def q11EdgeS001G017082P08LogP2 : Rat := ((1109994794727505564292075081565423969133693041 : Rat) / 707042853775026602690956412100819059502470432881)
def q11EdgeS001G017082P08LogP3 : Rat := ((36981235239530663436204134276499629861393015823360352050176437870089 : Rat) / 594522924827092394107236660758032664052768864291214644802799897721003529)
def q11EdgeS001G017082P08LogP4 : Rat := ((1232088444322157214469735618065422542256939319406958066878994302429322102757673287211827681 : Rat) / 499909597074333650235688832699499267813446628453962334628708434362047839633246693877619525960161)
def q11EdgeS001G017082P08LogP5 : Rat := ((41048978618472433828705467865617462152745072387748025656535158331664989793368109785427925107415301328640761350649 : Rat) / 420353185404423020674813279363741733414736610811582759184047978169754993625553592517232925510055289818154379582358637049)
def q11EdgeS001G017082P08LogP6 : Rat := ((1367611759841504565855283921489675742090395170863468971649611624899403430494588794298240252942412919904767152832893539986901542840867921 : Rat) / 353457508144960553809671246617763760793677554082882303572583177923702952424947108155945862910726426274270511811246695821811079155519114830453841)
theorem q11EdgeS001G017082P08LogH6_exact : hsum (q11EdgeS001G017082P08LogY ^ 2) 6 0 = q11EdgeS001G017082P08LogH6 := by
  have hBridge1 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt2 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge6 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge8 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082P08LogH5_exact : hsum (q11EdgeS001G017082P08LogY ^ 2) 5 1 = q11EdgeS001G017082P08LogH5 := by
  have hBridge1 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt2 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge6 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge8 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33316584379667516635929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 840858402928237735459609 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH6)) = q11EdgeS001G017082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P08LogY ^ 2) 5 0 q11EdgeS001G017082P08LogH6 q11EdgeS001G017082P08LogH5 q11EdgeS001G017082P08LogH6_exact hBridge32
theorem q11EdgeS001G017082P08LogH4_exact : hsum (q11EdgeS001G017082P08LogY ^ 2) 4 2 = q11EdgeS001G017082P08LogH4 := by
  have hBridge1 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt2 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge6 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge8 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P08LogH4 = N3.frac (9549291691627622739779060) (83244981889895535810501291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9249442432210615090055699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33316584379667516635929 : Int) * (1 : Int) * (9249442432210615090055699 : Int) = (33316584379667516635929 : Int) * 840858402928237735459609 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH5) = N3.frac (33316584379667516635929) (9249442432210615090055699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9249442432210615090055699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83244981889895535810501291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9249442432210615090055699 + (33316584379667516635929 : Int) * 9) * (83244981889895535810501291 : Int) = (9549291691627622739779060 : Int) * 9 * 9249442432210615090055699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH5)) = N3.frac (9549291691627622739779060) (83244981889895535810501291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83244981889895535810501291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83244981889895535810501291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9549291691627622739779060 : Int) * 83244981889895535810501291 = (9549291691627622739779060 : Int) * 83244981889895535810501291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH5)) = q11EdgeS001G017082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P08LogY ^ 2) 4 1 q11EdgeS001G017082P08LogH5 q11EdgeS001G017082P08LogH4 q11EdgeS001G017082P08LogH5_exact hBridge32
theorem q11EdgeS001G017082P08LogH3_exact : hsum (q11EdgeS001G017082P08LogY ^ 2) 3 3 = q11EdgeS001G017082P08LogH3 := by
  have hBridge1 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt2 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge6 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge8 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P08LogH3 = N3.frac (8024921222288757914429153602981446121427110864711) (54442299740677048407203643731763067581690223331837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P08LogH4 = N3.frac (9549291691627622739779060) (83244981889895535810501291) := rfl
  have hInt19 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83244981889895535810501291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7777471391525292629600520533109009654527174761691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33316584379667516635929 : Int) * (9549291691627622739779060 : Int) * (7777471391525292629600520533109009654527174761691 : Int) = (35349975823352183546947581410348066699990871860 : Int) * 840858402928237735459609 * 83244981889895535810501291 := rfl
  have hBridge23 : ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH4) = N3.frac (35349975823352183546947581410348066699990871860) (7777471391525292629600520533109009654527174761691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7777471391525292629600520533109009654527174761691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54442299740677048407203643731763067581690223331837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7777471391525292629600520533109009654527174761691 + (35349975823352183546947581410348066699990871860 : Int) * 7) * (54442299740677048407203643731763067581690223331837 : Int) = (8024921222288757914429153602981446121427110864711 : Int) * 7 * 7777471391525292629600520533109009654527174761691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH4)) = N3.frac (8024921222288757914429153602981446121427110864711) (54442299740677048407203643731763067581690223331837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54442299740677048407203643731763067581690223331837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54442299740677048407203643731763067581690223331837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8024921222288757914429153602981446121427110864711 : Int) * 54442299740677048407203643731763067581690223331837 = (8024921222288757914429153602981446121427110864711 : Int) * 54442299740677048407203643731763067581690223331837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH4)) = q11EdgeS001G017082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P08LogY ^ 2) 3 2 q11EdgeS001G017082P08LogH4 q11EdgeS001G017082P08LogH3 q11EdgeS001G017082P08LogH4_exact hBridge32
theorem q11EdgeS001G017082P08LogH2_exact : hsum (q11EdgeS001G017082P08LogY ^ 2) 2 4 = q11EdgeS001G017082P08LogH2 := by
  have hBridge1 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt2 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge6 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge8 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P08LogH2 = N3.frac (47115080036898954281142624819009309323750370568433079024007885189321279328) (228891326058430571731286114391842575660316012752117638249077960622586358665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P08LogH3 = N3.frac (8024921222288757914429153602981446121427110864711) (54442299740677048407203643731763067581690223331837) := rfl
  have hInt19 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54442299740677048407203643731763067581690223331837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45778265211686114346257222878368515132063202550423527649815592124517271733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33316584379667516635929 : Int) * (8024921222288757914429153602981446121427110864711 : Int) * (45778265211686114346257222878368515132063202550423527649815592124517271733 : Int) = (267362965042567986977080388128158838337433603601910274838458612960801519 : Int) * 840858402928237735459609 * 54442299740677048407203643731763067581690223331837 := rfl
  have hBridge23 : ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH3) = N3.frac (267362965042567986977080388128158838337433603601910274838458612960801519) (45778265211686114346257222878368515132063202550423527649815592124517271733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45778265211686114346257222878368515132063202550423527649815592124517271733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (228891326058430571731286114391842575660316012752117638249077960622586358665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45778265211686114346257222878368515132063202550423527649815592124517271733 + (267362965042567986977080388128158838337433603601910274838458612960801519 : Int) * 5) * (228891326058430571731286114391842575660316012752117638249077960622586358665 : Int) = (47115080036898954281142624819009309323750370568433079024007885189321279328 : Int) * 5 * 45778265211686114346257222878368515132063202550423527649815592124517271733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH3)) = N3.frac (47115080036898954281142624819009309323750370568433079024007885189321279328) (228891326058430571731286114391842575660316012752117638249077960622586358665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228891326058430571731286114391842575660316012752117638249077960622586358665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (228891326058430571731286114391842575660316012752117638249077960622586358665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47115080036898954281142624819009309323750370568433079024007885189321279328 : Int) * 228891326058430571731286114391842575660316012752117638249077960622586358665 = (47115080036898954281142624819009309323750370568433079024007885189321279328 : Int) * 228891326058430571731286114391842575660316012752117638249077960622586358665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH3)) = q11EdgeS001G017082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P08LogY ^ 2) 2 3 q11EdgeS001G017082P08LogH3 q11EdgeS001G017082P08LogH2 q11EdgeS001G017082P08LogH3_exact hBridge32
theorem q11EdgeS001G017082P08LogH1_exact : hsum (q11EdgeS001G017082P08LogY ^ 2) 1 5 = q11EdgeS001G017082P08LogH1 := by
  have hBridge1 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt2 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge6 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge8 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P08LogH1 = N3.frac (197174335492430852971337124359708546772194976134053626309317970991575126110659634605774920763989121) (577395584620855366022220601767921654324530855864326496496158241688165254776399931428650552483985955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P08LogH2 = N3.frac (47115080036898954281142624819009309323750370568433079024007885189321279328) (228891326058430571731286114391842575660316012752117638249077960622586358665) := rfl
  have hInt19 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (228891326058430571731286114391842575660316012752117638249077960622586358665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192465194873618455340740200589307218108176951954775498832052747229388418258799977142883517494661985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33316584379667516635929 : Int) * (47115080036898954281142624819009309323750370568433079024007885189321279328 : Int) * (192465194873618455340740200589307218108176951954775498832052747229388418258799977142883517494661985 : Int) = (1569713539604132543532307923467109554672674726426042492421741254062235950619885820963801089775712 : Int) * 840858402928237735459609 * 228891326058430571731286114391842575660316012752117638249077960622586358665 := rfl
  have hBridge23 : ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH2) = N3.frac (1569713539604132543532307923467109554672674726426042492421741254062235950619885820963801089775712) (192465194873618455340740200589307218108176951954775498832052747229388418258799977142883517494661985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192465194873618455340740200589307218108176951954775498832052747229388418258799977142883517494661985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (577395584620855366022220601767921654324530855864326496496158241688165254776399931428650552483985955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192465194873618455340740200589307218108176951954775498832052747229388418258799977142883517494661985 + (1569713539604132543532307923467109554672674726426042492421741254062235950619885820963801089775712 : Int) * 3) * (577395584620855366022220601767921654324530855864326496496158241688165254776399931428650552483985955 : Int) = (197174335492430852971337124359708546772194976134053626309317970991575126110659634605774920763989121 : Int) * 3 * 192465194873618455340740200589307218108176951954775498832052747229388418258799977142883517494661985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH2)) = N3.frac (197174335492430852971337124359708546772194976134053626309317970991575126110659634605774920763989121) (577395584620855366022220601767921654324530855864326496496158241688165254776399931428650552483985955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (577395584620855366022220601767921654324530855864326496496158241688165254776399931428650552483985955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (577395584620855366022220601767921654324530855864326496496158241688165254776399931428650552483985955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197174335492430852971337124359708546772194976134053626309317970991575126110659634605774920763989121 : Int) * 577395584620855366022220601767921654324530855864326496496158241688165254776399931428650552483985955 = (197174335492430852971337124359708546772194976134053626309317970991575126110659634605774920763989121 : Int) * 577395584620855366022220601767921654324530855864326496496158241688165254776399931428650552483985955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH2)) = q11EdgeS001G017082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P08LogY ^ 2) 1 4 q11EdgeS001G017082P08LogH2 q11EdgeS001G017082P08LogH1 q11EdgeS001G017082P08LogH2_exact hBridge32
theorem q11EdgeS001G017082P08LogH0_exact : hsum (q11EdgeS001G017082P08LogY ^ 2) 0 6 = q11EdgeS001G017082P08LogH0 := by
  have hBridge1 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt2 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge6 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge8 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P08LogH0 = N3.frac (164025701509349011019123759101975074403839209622680153551935006412973661281560145800559632987169507220542461275080166506668) (161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P08LogH1 = N3.frac (197174335492430852971337124359708546772194976134053626309317970991575126110659634605774920763989121) (577395584620855366022220601767921654324530855864326496496158241688165254776399931428650552483985955) := rfl
  have hInt19 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (577395584620855366022220601767921654324530855864326496496158241688165254776399931428650552483985955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33316584379667516635929 : Int) * (197174335492430852971337124359708546772194976134053626309317970991575126110659634605774920763989121 : Int) * (161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865 : Int) = (2189725128646148059320646546934507039165614460220791266076534817617988735722012681424956665798220640553025135872091242803 : Int) * 840858402928237735459609 * 577395584620855366022220601767921654324530855864326496496158241688165254776399931428650552483985955 := rfl
  have hBridge23 : ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH1) = N3.frac (2189725128646148059320646546934507039165614460220791266076534817617988735722012681424956665798220640553025135872091242803) (161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865 + (2189725128646148059320646546934507039165614460220791266076534817617988735722012681424956665798220640553025135872091242803 : Int) * 1) * (161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865 : Int) = (164025701509349011019123759101975074403839209622680153551935006412973661281560145800559632987169507220542461275080166506668 : Int) * 1 * 161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH1)) = N3.frac (164025701509349011019123759101975074403839209622680153551935006412973661281560145800559632987169507220542461275080166506668) (161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164025701509349011019123759101975074403839209622680153551935006412973661281560145800559632987169507220542461275080166506668 : Int) * 161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865 = (164025701509349011019123759101975074403839209622680153551935006412973661281560145800559632987169507220542461275080166506668 : Int) * 161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P08LogY ^ 2) * q11EdgeS001G017082P08LogH1)) = q11EdgeS001G017082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P08LogY ^ 2) 0 5 q11EdgeS001G017082P08LogH1 q11EdgeS001G017082P08LogH0 q11EdgeS001G017082P08LogH1_exact hBridge32
theorem q11EdgeS001G017082P08LogP0_exact : (q11EdgeS001G017082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P08LogP0 := by
  have hBridge1 : q11EdgeS001G017082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082P08LogP1_exact : (q11EdgeS001G017082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P08LogP1 := by
  have hBridge1 : q11EdgeS001G017082P08LogP1 = N3.frac (33316584379667516635929) (840858402928237735459609) := rfl
  have hBridge2 : q11EdgeS001G017082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt4 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge8 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge10 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33316584379667516635929 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 1 * 840858402928237735459609 := rfl
  have hBridge15 : (q11EdgeS001G017082P08LogP0 * (q11EdgeS001G017082P08LogY ^ 2)) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33316584379667516635929 : Int) * 840858402928237735459609 = (33316584379667516635929 : Int) * 840858402928237735459609 := rfl
  have hBridge19 : (q11EdgeS001G017082P08LogP0 * (q11EdgeS001G017082P08LogY ^ 2)) = q11EdgeS001G017082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P08LogY ^ 2) 0 q11EdgeS001G017082P08LogP0 q11EdgeS001G017082P08LogP1 q11EdgeS001G017082P08LogP0_exact hBridge19
theorem q11EdgeS001G017082P08LogP2_exact : (q11EdgeS001G017082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P08LogP2 := by
  have hBridge1 : q11EdgeS001G017082P08LogP2 = N3.frac (1109994794727505564292075081565423969133693041) (707042853775026602690956412100819059502470432881) := rfl
  have hBridge2 : q11EdgeS001G017082P08LogP1 = N3.frac (33316584379667516635929) (840858402928237735459609) := rfl
  have hBridge3 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt4 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge8 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge10 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge9.trans hBridge8
  have hInt11 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707042853775026602690956412100819059502470432881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33316584379667516635929 : Int) * (33316584379667516635929 : Int) * (707042853775026602690956412100819059502470432881 : Int) = (1109994794727505564292075081565423969133693041 : Int) * 840858402928237735459609 * 840858402928237735459609 := rfl
  have hBridge15 : (q11EdgeS001G017082P08LogP1 * (q11EdgeS001G017082P08LogY ^ 2)) = N3.frac (1109994794727505564292075081565423969133693041) (707042853775026602690956412100819059502470432881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707042853775026602690956412100819059502470432881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707042853775026602690956412100819059502470432881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1109994794727505564292075081565423969133693041 : Int) * 707042853775026602690956412100819059502470432881 = (1109994794727505564292075081565423969133693041 : Int) * 707042853775026602690956412100819059502470432881 := rfl
  have hBridge19 : (q11EdgeS001G017082P08LogP1 * (q11EdgeS001G017082P08LogY ^ 2)) = q11EdgeS001G017082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P08LogY ^ 2) 1 q11EdgeS001G017082P08LogP1 q11EdgeS001G017082P08LogP2 q11EdgeS001G017082P08LogP1_exact hBridge19
theorem q11EdgeS001G017082P08LogP3_exact : (q11EdgeS001G017082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P08LogP3 := by
  have hBridge1 : q11EdgeS001G017082P08LogP3 = N3.frac (36981235239530663436204134276499629861393015823360352050176437870089) (594522924827092394107236660758032664052768864291214644802799897721003529) := rfl
  have hBridge2 : q11EdgeS001G017082P08LogP2 = N3.frac (1109994794727505564292075081565423969133693041) (707042853775026602690956412100819059502470432881) := rfl
  have hBridge3 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt4 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge8 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge10 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge9.trans hBridge8
  have hInt11 : (707042853775026602690956412100819059502470432881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594522924827092394107236660758032664052768864291214644802799897721003529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1109994794727505564292075081565423969133693041 : Int) * (33316584379667516635929 : Int) * (594522924827092394107236660758032664052768864291214644802799897721003529 : Int) = (36981235239530663436204134276499629861393015823360352050176437870089 : Int) * 707042853775026602690956412100819059502470432881 * 840858402928237735459609 := rfl
  have hBridge15 : (q11EdgeS001G017082P08LogP2 * (q11EdgeS001G017082P08LogY ^ 2)) = N3.frac (36981235239530663436204134276499629861393015823360352050176437870089) (594522924827092394107236660758032664052768864291214644802799897721003529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594522924827092394107236660758032664052768864291214644802799897721003529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594522924827092394107236660758032664052768864291214644802799897721003529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36981235239530663436204134276499629861393015823360352050176437870089 : Int) * 594522924827092394107236660758032664052768864291214644802799897721003529 = (36981235239530663436204134276499629861393015823360352050176437870089 : Int) * 594522924827092394107236660758032664052768864291214644802799897721003529 := rfl
  have hBridge19 : (q11EdgeS001G017082P08LogP2 * (q11EdgeS001G017082P08LogY ^ 2)) = q11EdgeS001G017082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P08LogY ^ 2) 2 q11EdgeS001G017082P08LogP2 q11EdgeS001G017082P08LogP3 q11EdgeS001G017082P08LogP2_exact hBridge19
theorem q11EdgeS001G017082P08LogP4_exact : (q11EdgeS001G017082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P08LogP4 := by
  have hBridge1 : q11EdgeS001G017082P08LogP4 = N3.frac (1232088444322157214469735618065422542256939319406958066878994302429322102757673287211827681) (499909597074333650235688832699499267813446628453962334628708434362047839633246693877619525960161) := rfl
  have hBridge2 : q11EdgeS001G017082P08LogP3 = N3.frac (36981235239530663436204134276499629861393015823360352050176437870089) (594522924827092394107236660758032664052768864291214644802799897721003529) := rfl
  have hBridge3 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt4 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge8 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge10 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge9.trans hBridge8
  have hInt11 : (594522924827092394107236660758032664052768864291214644802799897721003529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (499909597074333650235688832699499267813446628453962334628708434362047839633246693877619525960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36981235239530663436204134276499629861393015823360352050176437870089 : Int) * (33316584379667516635929 : Int) * (499909597074333650235688832699499267813446628453962334628708434362047839633246693877619525960161 : Int) = (1232088444322157214469735618065422542256939319406958066878994302429322102757673287211827681 : Int) * 594522924827092394107236660758032664052768864291214644802799897721003529 * 840858402928237735459609 := rfl
  have hBridge15 : (q11EdgeS001G017082P08LogP3 * (q11EdgeS001G017082P08LogY ^ 2)) = N3.frac (1232088444322157214469735618065422542256939319406958066878994302429322102757673287211827681) (499909597074333650235688832699499267813446628453962334628708434362047839633246693877619525960161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (499909597074333650235688832699499267813446628453962334628708434362047839633246693877619525960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499909597074333650235688832699499267813446628453962334628708434362047839633246693877619525960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1232088444322157214469735618065422542256939319406958066878994302429322102757673287211827681 : Int) * 499909597074333650235688832699499267813446628453962334628708434362047839633246693877619525960161 = (1232088444322157214469735618065422542256939319406958066878994302429322102757673287211827681 : Int) * 499909597074333650235688832699499267813446628453962334628708434362047839633246693877619525960161 := rfl
  have hBridge19 : (q11EdgeS001G017082P08LogP3 * (q11EdgeS001G017082P08LogY ^ 2)) = q11EdgeS001G017082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P08LogY ^ 2) 3 q11EdgeS001G017082P08LogP3 q11EdgeS001G017082P08LogP4 q11EdgeS001G017082P08LogP3_exact hBridge19
theorem q11EdgeS001G017082P08LogP5_exact : (q11EdgeS001G017082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P08LogP5 := by
  have hBridge1 : q11EdgeS001G017082P08LogP5 = N3.frac (41048978618472433828705467865617462152745072387748025656535158331664989793368109785427925107415301328640761350649) (420353185404423020674813279363741733414736610811582759184047978169754993625553592517232925510055289818154379582358637049) := rfl
  have hBridge2 : q11EdgeS001G017082P08LogP4 = N3.frac (1232088444322157214469735618065422542256939319406958066878994302429322102757673287211827681) (499909597074333650235688832699499267813446628453962334628708434362047839633246693877619525960161) := rfl
  have hBridge3 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt4 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge8 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge10 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge9.trans hBridge8
  have hInt11 : (499909597074333650235688832699499267813446628453962334628708434362047839633246693877619525960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (420353185404423020674813279363741733414736610811582759184047978169754993625553592517232925510055289818154379582358637049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1232088444322157214469735618065422542256939319406958066878994302429322102757673287211827681 : Int) * (33316584379667516635929 : Int) * (420353185404423020674813279363741733414736610811582759184047978169754993625553592517232925510055289818154379582358637049 : Int) = (41048978618472433828705467865617462152745072387748025656535158331664989793368109785427925107415301328640761350649 : Int) * 499909597074333650235688832699499267813446628453962334628708434362047839633246693877619525960161 * 840858402928237735459609 := rfl
  have hBridge15 : (q11EdgeS001G017082P08LogP4 * (q11EdgeS001G017082P08LogY ^ 2)) = N3.frac (41048978618472433828705467865617462152745072387748025656535158331664989793368109785427925107415301328640761350649) (420353185404423020674813279363741733414736610811582759184047978169754993625553592517232925510055289818154379582358637049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (420353185404423020674813279363741733414736610811582759184047978169754993625553592517232925510055289818154379582358637049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (420353185404423020674813279363741733414736610811582759184047978169754993625553592517232925510055289818154379582358637049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41048978618472433828705467865617462152745072387748025656535158331664989793368109785427925107415301328640761350649 : Int) * 420353185404423020674813279363741733414736610811582759184047978169754993625553592517232925510055289818154379582358637049 = (41048978618472433828705467865617462152745072387748025656535158331664989793368109785427925107415301328640761350649 : Int) * 420353185404423020674813279363741733414736610811582759184047978169754993625553592517232925510055289818154379582358637049 := rfl
  have hBridge19 : (q11EdgeS001G017082P08LogP4 * (q11EdgeS001G017082P08LogY ^ 2)) = q11EdgeS001G017082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P08LogY ^ 2) 4 q11EdgeS001G017082P08LogP4 q11EdgeS001G017082P08LogP5 q11EdgeS001G017082P08LogP4_exact hBridge19
theorem q11EdgeS001G017082P08LogP6_exact : (q11EdgeS001G017082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P08LogP6 := by
  have hBridge1 : q11EdgeS001G017082P08LogP6 = N3.frac (1367611759841504565855283921489675742090395170863468971649611624899403430494588794298240252942412919904767152832893539986901542840867921) (353457508144960553809671246617763760793677554082882303572583177923702952424947108155945862910726426274270511811246695821811079155519114830453841) := rfl
  have hBridge2 : q11EdgeS001G017082P08LogP5 = N3.frac (41048978618472433828705467865617462152745072387748025656535158331664989793368109785427925107415301328640761350649) (420353185404423020674813279363741733414736610811582759184047978169754993625553592517232925510055289818154379582358637049) := rfl
  have hBridge3 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hInt4 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge8 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge10 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge9.trans hBridge8
  have hInt11 : (420353185404423020674813279363741733414736610811582759184047978169754993625553592517232925510055289818154379582358637049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353457508144960553809671246617763760793677554082882303572583177923702952424947108155945862910726426274270511811246695821811079155519114830453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41048978618472433828705467865617462152745072387748025656535158331664989793368109785427925107415301328640761350649 : Int) * (33316584379667516635929 : Int) * (353457508144960553809671246617763760793677554082882303572583177923702952424947108155945862910726426274270511811246695821811079155519114830453841 : Int) = (1367611759841504565855283921489675742090395170863468971649611624899403430494588794298240252942412919904767152832893539986901542840867921 : Int) * 420353185404423020674813279363741733414736610811582759184047978169754993625553592517232925510055289818154379582358637049 * 840858402928237735459609 := rfl
  have hBridge15 : (q11EdgeS001G017082P08LogP5 * (q11EdgeS001G017082P08LogY ^ 2)) = N3.frac (1367611759841504565855283921489675742090395170863468971649611624899403430494588794298240252942412919904767152832893539986901542840867921) (353457508144960553809671246617763760793677554082882303572583177923702952424947108155945862910726426274270511811246695821811079155519114830453841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353457508144960553809671246617763760793677554082882303572583177923702952424947108155945862910726426274270511811246695821811079155519114830453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353457508144960553809671246617763760793677554082882303572583177923702952424947108155945862910726426274270511811246695821811079155519114830453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1367611759841504565855283921489675742090395170863468971649611624899403430494588794298240252942412919904767152832893539986901542840867921 : Int) * 353457508144960553809671246617763760793677554082882303572583177923702952424947108155945862910726426274270511811246695821811079155519114830453841 = (1367611759841504565855283921489675742090395170863468971649611624899403430494588794298240252942412919904767152832893539986901542840867921 : Int) * 353457508144960553809671246617763760793677554082882303572583177923702952424947108155945862910726426274270511811246695821811079155519114830453841 := rfl
  have hBridge19 : (q11EdgeS001G017082P08LogP5 * (q11EdgeS001G017082P08LogY ^ 2)) = q11EdgeS001G017082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P08LogY ^ 2) 5 q11EdgeS001G017082P08LogP5 q11EdgeS001G017082P08LogP6 q11EdgeS001G017082P08LogP5_exact hBridge19
def q11EdgeS001G017082P08LogPositive : QI := ⟨((159239261111 : Rat) / 549755813888), ((39809815719 : Rat) / 137438953472)⟩
theorem q11EdgeS001G017082P08LogPositive_exact : logPos q11EdgeS001G017082P08LogArgument q11EdgeS001G017082P08LogK = q11EdgeS001G017082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082P08LogArgument q11EdgeS001G017082P08LogK q11EdgeS001G017082P08LogDown q11EdgeS001G017082P08LogUp q11EdgeS001G017082P08LogY q11EdgeS001G017082P08LogH0 q11EdgeS001G017082P08LogP6 q11EdgeS001G017082P08LogPositive
    q11EdgeS001G017082P08LogDown_exact q11EdgeS001G017082P08LogUp_exact q11EdgeS001G017082P08LogY_exact q11EdgeS001G017082P08LogH0_exact q11EdgeS001G017082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P08LogDown = N3.frac (367227502715) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G017082P08LogUp = N3.frac (734455005431) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082P08LogY = N3.frac (-182528311173) (916983316603) := rfl
  have hBridge7 : q11EdgeS001G017082P08LogH0 = N3.frac (164025701509349011019123759101975074403839209622680153551935006412973661281560145800559632987169507220542461275080166506668) (161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865) := rfl
  have hBridge8 : q11EdgeS001G017082P08LogP6 = N3.frac (1367611759841504565855283921489675742090395170863468971649611624899403430494588794298240252942412919904767152832893539986901542840867921) (353457508144960553809671246617763760793677554082882303572583177923702952424947108155945862910726426274270511811246695821811079155519114830453841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367227502715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367227502714 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (916983316603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916983316602 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182528311173 : Int) * 1 < (0 : Int) * 916983316603 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182528311172 rfl
  have hBridge16 : q11EdgeS001G017082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G017082P08LogY) = N3.frac (182528311173) (916983316603) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182528311173) (916983316603))
  have hInt18 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182528311173 : Int) * (164025701509349011019123759101975074403839209622680153551935006412973661281560145800559632987169507220542461275080166506668 : Int) * (148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595 : Int) = (-29939334285468072051958427355162797419673790719866938985779014066819006990653712259599797887424751330448244709477134982649749083401564 : Int) * 916983316603 * 161835976380702862959803112555040567364673595162459362285858471595355672545838133119134676321371286579989436139208075263865 := rfl
  have hBridge22 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogH0) = N3.frac (-29939334285468072051958427355162797419673790719866938985779014066819006990653712259599797887424751330448244709477134982649749083401564) (148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-29939334285468072051958427355162797419673790719866938985779014066819006990653712259599797887424751330448244709477134982649749083401564 : Int) * (148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595 : Int) = (-59878668570936144103916854710325594839347581439733877971558028133638013981307424519199595774849502660896489418954269965299498166803128 : Int) * 1 * 148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogH0)) = N3.frac (-59878668570936144103916854710325594839347581439733877971558028133638013981307424519199595774849502660896489418954269965299498166803128) (148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (353457508144960553809671246617763760793677554082882303572583177923702952424947108155945862910726426274270511811246695821811079155519114830453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324114638096997814732999986540642559587728783136278318679683998232562784601611120673692988706394685668978134445079279850909426070118478349392367147880422123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182528311173 : Int) * (1367611759841504565855283921489675742090395170863468971649611624899403430494588794298240252942412919904767152832893539986901542840867921 : Int) * (324114638096997814732999986540642559587728783136278318679683998232562784601611120673692988706394685668978134445079279850909426070118478349392367147880422123 : Int) = (249627864864204290556933534507931235559145343241903767555490625794236464183379980738348085055386974293832864398391640536710683155771730305681581333 : Int) * 916983316603 * 353457508144960553809671246617763760793677554082882303572583177923702952424947108155945862910726426274270511811246695821811079155519114830453841 := rfl
  have hBridge32 : ((-q11EdgeS001G017082P08LogY) * q11EdgeS001G017082P08LogP6) = N3.frac (249627864864204290556933534507931235559145343241903767555490625794236464183379980738348085055386974293832864398391640536710683155771730305681581333) (324114638096997814732999986540642559587728783136278318679683998232562784601611120673692988706394685668978134445079279850909426070118478349392367147880422123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (916983316603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182528311173 : Int) * (-182528311173 : Int) * (840858402928237735459609 : Int) = (33316584379667516635929 : Int) * 916983316603 * 916983316603 := rfl
  have hBridge37 : (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) = N3.frac (33316584379667516635929) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G017082P08LogY ^ 2) = (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogY) := pow_two q11EdgeS001G017082P08LogY
  have hBridge39 : (q11EdgeS001G017082P08LogY ^ 2) = N3.frac (33316584379667516635929) (840858402928237735459609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 840858402928237735459609 - (33316584379667516635929 : Int) * 1) * (840858402928237735459609 : Int) = (807541818548570218823680 : Int) * 1 * 840858402928237735459609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G017082P08LogY ^ 2)) = N3.frac (807541818548570218823680) (840858402928237735459609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (324114638096997814732999986540642559587728783136278318679683998232562784601611120673692988706394685668978134445079279850909426070118478349392367147880422123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (840858402928237735459609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311272532159494795930973131732826091329166345708741330033261538133383517898359301176835154815218498129812669265088608517767407149874835317318529309432872960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (807541818548570218823680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (249627864864204290556933534507931235559145343241903767555490625794236464183379980738348085055386974293832864398391640536710683155771730305681581333 : Int) * 840858402928237735459609 * (311272532159494795930973131732826091329166345708741330033261538133383517898359301176835154815218498129812669265088608517767407149874835317318529309432872960 : Int) = (249627864864204290556933534507931235559145343241903767555490625794236464183379980738348085055386974293832864398391640536710683155771730305681581333 : Int) * 324114638096997814732999986540642559587728783136278318679683998232562784601611120673692988706394685668978134445079279850909426070118478349392367147880422123 * (807541818548570218823680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G017082P08LogY) * q11EdgeS001G017082P08LogP6) / ((1 : Rat) - (q11EdgeS001G017082P08LogY ^ 2))) = N3.frac (249627864864204290556933534507931235559145343241903767555490625794236464183379980738348085055386974293832864398391640536710683155771730305681581333) (311272532159494795930973131732826091329166345708741330033261538133383517898359301176835154815218498129812669265088608517767407149874835317318529309432872960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (311272532159494795930973131732826091329166345708741330033261538133383517898359301176835154815218498129812669265088608517767407149874835317318529309432872960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (155636266079747397965486565866413045664583172854370665016630769066691758949179650588417577407609249064906334632544304258883703574937417658659264654716436480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (249627864864204290556933534507931235559145343241903767555490625794236464183379980738348085055386974293832864398391640536710683155771730305681581333 : Int) * (155636266079747397965486565866413045664583172854370665016630769066691758949179650588417577407609249064906334632544304258883703574937417658659264654716436480 : Int) = (249627864864204290556933534507931235559145343241903767555490625794236464183379980738348085055386974293832864398391640536710683155771730305681581333 : Int) * 1 * 311272532159494795930973131732826091329166345708741330033261538133383517898359301176835154815218498129812669265088608517767407149874835317318529309432872960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G017082P08LogY) * q11EdgeS001G017082P08LogP6) / ((1 : Rat) - (q11EdgeS001G017082P08LogY ^ 2)))) = N3.frac (249627864864204290556933534507931235559145343241903767555490625794236464183379980738348085055386974293832864398391640536710683155771730305681581333) (155636266079747397965486565866413045664583172854370665016630769066691758949179650588417577407609249064906334632544304258883703574937417658659264654716436480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G017082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G017082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G017082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G017082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734455005431 : Int) * 549755813888 - (367227502715 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G017082P08LogUp - q11EdgeS001G017082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734455005430 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367227502715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (734455005430 : Int) = (1 : Int) * 1099511627776 * (367227502715 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G017082P08LogUp - q11EdgeS001G017082P08LogDown) / q11EdgeS001G017082P08LogDown) = N3.frac (1) (734455005430) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (155636266079747397965486565866413045664583172854370665016630769066691758949179650588417577407609249064906334632544304258883703574937417658659264654716436480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2396798497628109928668493114342760903234580861957308241256113843627053087817366619061630692077182435599557553341182285586809035054036231943352675682633121792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-59878668570936144103916854710325594839347581439733877971558028133638013981307424519199595774849502660896489418954269965299498166803128 : Int) * 155636266079747397965486565866413045664583172854370665016630769066691758949179650588417577407609249064906334632544304258883703574937417658659264654716436480 - (249627864864204290556933534507931235559145343241903767555490625794236464183379980738348085055386974293832864398391640536710683155771730305681581333 : Int) * 148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595) * (2396798497628109928668493114342760903234580861957308241256113843627053087817366619061630692077182435599557553341182285586809035054036231943352675682633121792 : Int) = (-967090582045086920757067045322615652348741770601784624700988130607679130529386962205252475901085568310391048423180120822399489777490849856452385508982441949 : Int) * 148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595 * 155636266079747397965486565866413045664583172854370665016630769066691758949179650588417577407609249064906334632544304258883703574937417658659264654716436480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P08LogY) * q11EdgeS001G017082P08LogP6) / ((1 : Rat) - (q11EdgeS001G017082P08LogY ^ 2))))) = N3.frac (-967090582045086920757067045322615652348741770601784624700988130607679130529386962205252475901085568310391048423180120822399489777490849856452385508982441949) (2396798497628109928668493114342760903234580861957308241256113843627053087817366619061630692077182435599557553341182285586809035054036231943352675682633121792) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G017082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2396798497628109928668493114342760903234580861957308241256113843627053087817366619061630692077182435599557553341182285586809035054036231943352675682633121792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1142882584394507374128576810046558810822763854006437416675621911824728530796702680140319200552550523566988732023802893441586034323709598514248216477696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-967090582045086920757067045322615652348741770601784624700988130607679130529386962205252475901085568310391048423180120822399489777490849856452385508982441949 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2396798497628109928668493114342760903234580861957308241256113843627053087817366619061630692077182435599557553341182285586809035054036231943352675682633121792) * (1142882584394507374128576810046558810822763854006437416675621911824728530796702680140319200552550523566988732023802893441586034323709598514248216477696000000000000000000000 : Int) = (331041116216731186577831681413009546695877097559752769469947035434709758717651586357704023938300012273176025519519752698888604707832601776090602205342614458650685136372607 : Int) * 2396798497628109928668493114342760903234580861957308241256113843627053087817366619061630692077182435599557553341182285586809035054036231943352675682633121792 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P08LogY) * q11EdgeS001G017082P08LogP6) / ((1 : Rat) - (q11EdgeS001G017082P08LogY ^ 2))))) + ((q11EdgeS001G017082P08LogK : Rat) * L2.lo)) = N3.frac (331041116216731186577831681413009546695877097559752769469947035434709758717651586357704023938300012273176025519519752698888604707832601776090602205342614458650685136372607) (1142882584394507374128576810046558810822763854006437416675621911824728530796702680140319200552550523566988732023802893441586034323709598514248216477696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (155636266079747397965486565866413045664583172854370665016630769066691758949179650588417577407609249064906334632544304258883703574937417658659264654716436480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11983992488140549643342465571713804516172904309786541206280569218135265439086833095308153460385912177997787766705911427934045175270181159716763378413165608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-59878668570936144103916854710325594839347581439733877971558028133638013981307424519199595774849502660896489418954269965299498166803128 : Int) * 155636266079747397965486565866413045664583172854370665016630769066691758949179650588417577407609249064906334632544304258883703574937417658659264654716436480 + (249627864864204290556933534507931235559145343241903767555490625794236464183379980738348085055386974293832864398391640536710683155771730305681581333 : Int) * 148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595) * (11983992488140549643342465571713804516172904309786541206280569218135265439086833095308153460385912177997787766705911427934045175270181159716763378413165608960 : Int) = (-4835452871782743414697874480845313947522298576900540264251760449492839280334519326785745345799822743022361200865639486759684806234009043293415460469948684463 : Int) * 148400890367261683445137659222603608847269236670611722627094836648573713182492283851973932814595933857091898203634888461378972060450595 * 155636266079747397965486565866413045664583172854370665016630769066691758949179650588417577407609249064906334632544304258883703574937417658659264654716436480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P08LogY) * q11EdgeS001G017082P08LogP6) / ((1 : Rat) - (q11EdgeS001G017082P08LogY ^ 2))))) = N3.frac (-4835452871782743414697874480845313947522298576900540264251760449492839280334519326785745345799822743022361200865639486759684806234009043293415460469948684463) (11983992488140549643342465571713804516172904309786541206280569218135265439086833095308153460385912177997787766705911427934045175270181159716763378413165608960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11983992488140549643342465571713804516172904309786541206280569218135265439086833095308153460385912177997787766705911427934045175270181159716763378413165608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734455005430 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11983992488140549643342465571713804516172904309786541206280569218135265439086833095308153460385912177997787766705911427934045175270181159716763378413165608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4835452871782743414697874480845313947522298576900540264251760449492839280334519326785745345799822743022361200865639486759684806234009043293415460469948684463 : Int) * 734455005430 + (1 : Int) * 11983992488140549643342465571713804516172904309786541206280569218135265439086833095308153460385912177997787766705911427934045175270181159716763378413165608960) * (11983992488140549643342465571713804516172904309786541206280569218135265439086833095308153460385912177997787766705911427934045175270181159716763378413165608960 : Int) = (-4835452871766426564244762919642862213593874249630892964913337120904100834845979516400744681763558373192391517220947292444134777580793543925435094631900911791 : Int) * 11983992488140549643342465571713804516172904309786541206280569218135265439086833095308153460385912177997787766705911427934045175270181159716763378413165608960 * 734455005430 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P08LogY) * q11EdgeS001G017082P08LogP6) / ((1 : Rat) - (q11EdgeS001G017082P08LogY ^ 2))))) + ((q11EdgeS001G017082P08LogUp - q11EdgeS001G017082P08LogDown) / q11EdgeS001G017082P08LogDown)) = N3.frac (-4835452871766426564244762919642862213593874249630892964913337120904100834845979516400744681763558373192391517220947292444134777580793543925435094631900911791) (11983992488140549643342465571713804516172904309786541206280569218135265439086833095308153460385912177997787766705911427934045175270181159716763378413165608960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G017082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11983992488140549643342465571713804516172904309786541206280569218135265439086833095308153460385912177997787766705911427934045175270181159716763378413165608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1142882584394507374128576810046558810822763854006437416675621911824728530796702680140319200552550523566988732023802893441586034323709598514248216477696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4835452871766426564244762919642862213593874249630892964913337120904100834845979516400744681763558373192391517220947292444134777580793543925435094631900911791 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 11983992488140549643342465571713804516172904309786541206280569218135265439086833095308153460385912177997787766705911427934045175270181159716763378413165608960) * (1142882584394507374128576810046558810822763854006437416675621911824728530796702680140319200552550523566988732023802893441586034323709598514248216477696000000000000000000000 : Int) = (331041119884468006756107390513576086249822359414853779135224176666635852678150001717549467967245582403988849611940256681991446950394573133890215975663647851911332278631553 : Int) * 11983992488140549643342465571713804516172904309786541206280569218135265439086833095308153460385912177997787766705911427934045175270181159716763378413165608960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P08LogY) * q11EdgeS001G017082P08LogP6) / ((1 : Rat) - (q11EdgeS001G017082P08LogY ^ 2))))) + ((q11EdgeS001G017082P08LogUp - q11EdgeS001G017082P08LogDown) / q11EdgeS001G017082P08LogDown)) + ((q11EdgeS001G017082P08LogK : Rat) * L2.hi)) = N3.frac (331041119884468006756107390513576086249822359414853779135224176666635852678150001717549467967245582403988849611940256681991446950394573133890215975663647851911332278631553) (1142882584394507374128576810046558810822763854006437416675621911824728530796702680140319200552550523566988732023802893441586034323709598514248216477696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1142882584394507374128576810046558810822763854006437416675621911824728530796702680140319200552550523566988732023802893441586034323709598514248216477696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318478522222 : Int) * 1142882584394507374128576810046558810822763854006437416675621911824728530796702680140319200552550523566988732023802893441586034323709598514248216477696000000000000000000000 ≤ (331041116216731186577831681413009546695877097559752769469947035434709758717651586357704023938300012273176025519519752698888604707832601776090602205342614458650685136372607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019190593864857463314317343364217784314582446246215232581348613302216218792179767076780086113594202878966519855923057118038763855867913336581323850095858870693666626732032 rfl
  have hInt115 : (331041116216731186577831681413009546695877097559752769469947035434709758717651586357704023938300012273176025519519752698888604707832601776090602205342614458650685136372607 : Int) * 1099511627776 < ((318478522222 : Int)+1) * 1142882584394507374128576810046558810822763854006437416675621911824728530796702680140319200552550523566988732023802893441586034323709598514248216477696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123691990529649910814259466682341026508181407760222184094273298522512312004522913063539114438956320688022212167879836323547270467841685177666892627600141129306333373267967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P08LogY) * q11EdgeS001G017082P08LogP6) / ((1 : Rat) - (q11EdgeS001G017082P08LogY ^ 2))))) + ((q11EdgeS001G017082P08LogK : Rat) * L2.lo))) = N3.frac (318478522222) 1099511627776 := root129_rdn_cert (318478522222 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1142882584394507374128576810046558810822763854006437416675621911824728530796702680140319200552550523566988732023802893441586034323709598514248216477696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318478525752 : Int)-1) * 1142882584394507374128576810046558810822763854006437416675621911824728530796702680140319200552550523566988732023802893441586034323709598514248216477696000000000000000000000 < (331041119884468006756107390513576086249822359414853779135224176666635852678150001717549467967245582403988849611940256681991446950394573133890215975663647851911332278631553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505831673834461589651327477816018215885614243498550246390527294072366353800646503933764811597170006808549406195209775092370991654437006784409398375378746498990020784816127 rfl
  have hInt119 : (331041119884468006756107390513576086249822359414853779135224176666635852678150001717549467967245582403988849611940256681991446950394573133890215975663647851911332278631553 : Int) * 1099511627776 ≤ (318478525752 : Int) * 1142882584394507374128576810046558810822763854006437416675621911824728530796702680140319200552550523566988732023802893441586034323709598514248216477696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 637050910560045784477249332230540594937149610507887170285094617752362176996056176206554388955380516758439325828593118349215042669272591729838818102317253501009979215183872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P08LogY) * q11EdgeS001G017082P08LogP6) / ((1 : Rat) - (q11EdgeS001G017082P08LogY ^ 2))))) + ((q11EdgeS001G017082P08LogUp - q11EdgeS001G017082P08LogDown) / q11EdgeS001G017082P08LogDown)) + ((q11EdgeS001G017082P08LogK : Rat) * L2.hi))) = N3.frac (318478525752) 1099511627776 := root129_rup_cert (318478525752 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G017082P08LogPositive.lo = N3.frac (159239261111) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G017082P08LogPositive.hi = N3.frac (39809815719) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318478522222 : Int) * 549755813888 = (159239261111 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P08LogY) * q11EdgeS001G017082P08LogP6) / ((1 : Rat) - (q11EdgeS001G017082P08LogY ^ 2))))) + ((q11EdgeS001G017082P08LogK : Rat) * L2.lo))) = q11EdgeS001G017082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318478525752 : Int) * 137438953472 = (39809815719 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G017082P08LogY * q11EdgeS001G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P08LogY) * q11EdgeS001G017082P08LogP6) / ((1 : Rat) - (q11EdgeS001G017082P08LogY ^ 2))))) + ((q11EdgeS001G017082P08LogUp - q11EdgeS001G017082P08LogDown) / q11EdgeS001G017082P08LogDown)) + ((q11EdgeS001G017082P08LogK : Rat) * L2.hi))) = q11EdgeS001G017082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G017082P08LogValue : QI := ⟨((159239261111 : Rat) / 549755813888), ((39809815719 : Rat) / 137438953472)⟩
theorem q11EdgeS001G017082P08LogValue_exact : logI q11EdgeS001G017082P08LogArgument = q11EdgeS001G017082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082P08LogArgument q11EdgeS001G017082P08LogK q11EdgeS001G017082P08LogPositive q11EdgeS001G017082P08LogValue q11EdgeS001G017082P08LogK_exact q11EdgeS001G017082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P08LogArgument = N3.frac (2095585224581952105912629623886889605793521) (1568591884041326121709456102087488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt7 : (0 : Int) * 1568591884041326121709456102087488025000000 < (2095585224581952105912629623886889605793521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095585224581952105912629623886889605793520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P08LogPositive.lo = N3.frac (159239261111) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G017082P08LogPositive.hi = N3.frac (39809815719) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G017082P08LogValue.lo = N3.frac (159239261111) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G017082P08LogValue.hi = N3.frac (39809815719) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159239261111 : Int) * 549755813888 = (159239261111 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G017082P08LogPositive.lo = q11EdgeS001G017082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39809815719 : Int) * 137438953472 = (39809815719 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G017082P08LogPositive.hi = q11EdgeS001G017082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082P08AtanMagnitude : Rat := ((206013053820587380577 : Rat) / 18046247675000000000)
def q11EdgeS001G017082P08AtanReduced : Rat := ((18046247675000000000 : Rat) / 206013053820587380577)
def q11EdgeS001G017082P08AtanRatio : Rat := ((18046247675000000000 : Rat) / 206013053820587380577)
def q11EdgeS001G017082P08AtanDown : Rat := ((12039321531 : Rat) / 137438953472)
def q11EdgeS001G017082P08AtanUp : Rat := ((96314572249 : Rat) / 1099511627776)
def q11EdgeS001G017082P08AtanIndex : Nat := 0
theorem q11EdgeS001G017082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082P08AtanArgument = q11EdgeS001G017082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082P08AtanArgument = N3.frac (206013053820587380577) (18046247675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18046247675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18046247674999999999 rfl
  have hInt5 : (0 : Int) * 18046247675000000000 ≤ (206013053820587380577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206013053820587380577 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082P08AtanMagnitude = N3.frac (206013053820587380577) (18046247675000000000) := rfl
  have hInt8 : (18046247675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18046247675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206013053820587380577 : Int) * 18046247675000000000 = (206013053820587380577 : Int) * 18046247675000000000 := rfl
  have hBridge11 : q11EdgeS001G017082P08AtanArgument = q11EdgeS001G017082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082P08AtanMagnitude = q11EdgeS001G017082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G017082P08AtanMagnitude = N3.frac (206013053820587380577) (18046247675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18046247675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18046247674999999999 rfl
  have hInt5 : (1 : Int) * 18046247675000000000 < (206013053820587380577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187966806145587380576 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (18046247675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (206013053820587380577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206013053820587380577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 18046247675000000000 * (206013053820587380577 : Int) = (18046247675000000000 : Int) * 1 * (206013053820587380577 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082P08AtanMagnitude) = N3.frac (18046247675000000000) (206013053820587380577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082P08AtanReduced = N3.frac (18046247675000000000) (206013053820587380577) := rfl
  have hInt14 : (206013053820587380577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (206013053820587380577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (18046247675000000000 : Int) * 206013053820587380577 = (18046247675000000000 : Int) * 206013053820587380577 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082P08AtanMagnitude) = q11EdgeS001G017082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082P08AtanIndex_exact : atIdx q11EdgeS001G017082P08AtanReduced = q11EdgeS001G017082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G017082P08AtanReduced = N3.frac (18046247675000000000) (206013053820587380577) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (206013053820587380577 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206013053820587380576 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (18046247675000000000 : Int) * 8 < (1 : Int) * 206013053820587380577 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61643072420587380576 rfl
  have hBridge13 : q11EdgeS001G017082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082P08AtanIndex]
theorem q11EdgeS001G017082P08AtanRatio_exact : (q11EdgeS001G017082P08AtanReduced - (q11EdgeS001G017082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082P08AtanReduced * ((q11EdgeS001G017082P08AtanIndex : Rat) / 4)) = q11EdgeS001G017082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G017082P08AtanReduced = N3.frac (18046247675000000000) (206013053820587380577) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (206013053820587380577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206013053820587380577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((18046247675000000000 : Int) * 1 - (0 : Int) * 206013053820587380577) * (206013053820587380577 : Int) = (18046247675000000000 : Int) * 206013053820587380577 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082P08AtanReduced - ((q11EdgeS001G017082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (18046247675000000000) (206013053820587380577) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (206013053820587380577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18046247675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 206013053820587380577 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082P08AtanReduced * ((q11EdgeS001G017082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082P08AtanReduced * ((q11EdgeS001G017082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (206013053820587380577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (206013053820587380577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (18046247675000000000 : Int) * 1 * (206013053820587380577 : Int) = (18046247675000000000 : Int) * 206013053820587380577 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P08AtanReduced - ((q11EdgeS001G017082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P08AtanReduced * ((q11EdgeS001G017082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18046247675000000000) (206013053820587380577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082P08AtanRatio = N3.frac (18046247675000000000) (206013053820587380577) := rfl
  have hInt35 : (206013053820587380577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (206013053820587380577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (18046247675000000000 : Int) * 206013053820587380577 = (18046247675000000000 : Int) * 206013053820587380577 := rfl
  have hBridge38 : ((q11EdgeS001G017082P08AtanReduced - ((q11EdgeS001G017082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P08AtanReduced * ((q11EdgeS001G017082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082P08AtanDown_exact : rdn q11EdgeS001G017082P08AtanRatio = q11EdgeS001G017082P08AtanDown := by
  have hBridge1 : q11EdgeS001G017082P08AtanRatio = N3.frac (18046247675000000000) (206013053820587380577) := rfl
  have hInt2 : 0 < (206013053820587380577 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96314572248 : Int) * 206013053820587380577 ≤ (18046247675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154029724419461572904 rfl
  have hInt4 : (18046247675000000000 : Int) * 1099511627776 < ((96314572248 : Int)+1) * 206013053820587380577 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51983329401125807672 rfl
  have hBridge5 : (rdn q11EdgeS001G017082P08AtanRatio) = N3.frac (96314572248) 1099511627776 := root129_rdn_cert (96314572248 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96314572248 : Int) * 137438953472 = (12039321531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082P08AtanRatio) = q11EdgeS001G017082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082P08AtanUp_exact : rup q11EdgeS001G017082P08AtanRatio = q11EdgeS001G017082P08AtanUp := by
  have hBridge1 : q11EdgeS001G017082P08AtanRatio = N3.frac (18046247675000000000) (206013053820587380577) := rfl
  have hInt2 : 0 < (206013053820587380577 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96314572249 : Int)-1) * 206013053820587380577 < (18046247675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154029724419461572903 rfl
  have hInt4 : (18046247675000000000 : Int) * 1099511627776 ≤ (96314572249 : Int) * 206013053820587380577 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51983329401125807673 rfl
  have hBridge5 : (rup q11EdgeS001G017082P08AtanRatio) = N3.frac (96314572249) 1099511627776 := root129_rup_cert (96314572249 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P08AtanUp = N3.frac (96314572249) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96314572249 : Int) * 1099511627776 = (96314572249 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082P08AtanRatio) = q11EdgeS001G017082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082P08AtanH0 : Rat := ((923532050778333833404700543569731991284746776026275258307574885763515467893519562094206809809866183122777434518133 : Rat) / (385 * 2 ^ 370))
def q11EdgeS001G017082P08AtanH1 : Rat := ((48791737104496345324629503228397416034752261069401881049552062040244983292003545933287506761 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS001G017082P08AtanH2 : Rat := ((516151342284231062028422541656055707651169048129832291010551811811653 : Rat) / (385 * 2 ^ 222))
def q11EdgeS001G017082P08AtanH3 : Rat := ((3901653632994899129381153978867859203069344791 : Rat) / (77 * 2 ^ 148))
def q11EdgeS001G017082P08AtanH4 : Rat := ((206479617879923187746975 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G017082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P08AtanP1 : Rat := ((144945262926800183961 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G017082P08AtanP2 : Rat := ((21009129244919235830709266554143441649521 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G017082P08AtanP3 : Rat := ((3045173762267945655373515079007049230959059807059732087532681 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G017082P08AtanP4 : Rat := ((441383511629720700283018364961351934019200111476582522719792246348085305399529441 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G017082P08AtanP5 : Rat := ((63976449144724233665122898997485941361142082292660258042809629132792683760591700986863294521635495801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G017082P08AtanP6 : Rat := ((9273083242405114802842439730840789172450968667152942384898776704925162432936553581557844539456428214386145864954243047761 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G017082P08AtanH6_exact : hsum (-q11EdgeS001G017082P08AtanDown ^ 2) 6 0 = q11EdgeS001G017082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12039321531 : Int) * (12039321531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08AtanDown ^ 2) = (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) := pow_two q11EdgeS001G017082P08AtanDown
  have hBridge8 : (q11EdgeS001G017082P08AtanDown ^ 2) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P08AtanDown ^ 2)) = N3.frac (-144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082P08AtanH5_exact : hsum (-q11EdgeS001G017082P08AtanDown ^ 2) 5 1 = q11EdgeS001G017082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12039321531 : Int) * (12039321531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08AtanDown ^ 2) = (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) := pow_two q11EdgeS001G017082P08AtanDown
  have hBridge8 : (q11EdgeS001G017082P08AtanDown ^ 2) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P08AtanDown ^ 2)) = N3.frac (-144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-144945262926800183961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH6)) = q11EdgeS001G017082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P08AtanDown ^ 2) 5 0 q11EdgeS001G017082P08AtanH6 q11EdgeS001G017082P08AtanH5 q11EdgeS001G017082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c088101f91b041b4 : q11EdgeS001G017082P08AtanH4 = N3.frac (206479617879923187746975) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanH4_exact : hsum (-q11EdgeS001G017082P08AtanDown ^ 2) 4 2 = q11EdgeS001G017082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12039321531 : Int) * (12039321531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08AtanDown ^ 2) = (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) := pow_two q11EdgeS001G017082P08AtanDown
  have hBridge8 : (q11EdgeS001G017082P08AtanDown ^ 2) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P08AtanDown ^ 2)) = N3.frac (-144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P08AtanH4 = N3.frac (206479617879923187746975) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c088101f91b041b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-144945262926800183961 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-144945262926800183961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH5) = N3.frac (-144945262926800183961) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-144945262926800183961 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206479617879923187746975 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH5)) = N3.frac (206479617879923187746975) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206479617879923187746975 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206479617879923187746975 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH5)) = q11EdgeS001G017082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P08AtanDown ^ 2) 4 1 q11EdgeS001G017082P08AtanH5 q11EdgeS001G017082P08AtanH4 q11EdgeS001G017082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9843968abc48ca84 : q11EdgeS001G017082P08AtanH3 = N3.frac (3901653632994899129381153978867859203069344791) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanH3_exact : hsum (-q11EdgeS001G017082P08AtanDown ^ 2) 3 3 = q11EdgeS001G017082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12039321531 : Int) * (12039321531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08AtanDown ^ 2) = (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) := pow_two q11EdgeS001G017082P08AtanDown
  have hBridge8 : (q11EdgeS001G017082P08AtanDown ^ 2) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P08AtanDown ^ 2)) = N3.frac (-144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P08AtanH3 = N3.frac (3901653632994899129381153978867859203069344791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9843968abc48ca84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P08AtanH4 = N3.frac (206479617879923187746975) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c088101f91b041b4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-144945262926800183961 : Int) * (206479617879923187746975 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-3325360278070077647018919588321774569029775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH4) = N3.frac (-3325360278070077647018919588321774569029775) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-3325360278070077647018919588321774569029775 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3901653632994899129381153978867859203069344791 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH4)) = N3.frac (3901653632994899129381153978867859203069344791) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3901653632994899129381153978867859203069344791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3901653632994899129381153978867859203069344791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH4)) = q11EdgeS001G017082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P08AtanDown ^ 2) 3 2 q11EdgeS001G017082P08AtanH4 q11EdgeS001G017082P08AtanH3 q11EdgeS001G017082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b886b4d59140c479 : q11EdgeS001G017082P08AtanH2 = N3.frac (516151342284231062028422541656055707651169048129832291010551811811653) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanH2_exact : hsum (-q11EdgeS001G017082P08AtanDown ^ 2) 2 4 = q11EdgeS001G017082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12039321531 : Int) * (12039321531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08AtanDown ^ 2) = (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) := pow_two q11EdgeS001G017082P08AtanDown
  have hBridge8 : (q11EdgeS001G017082P08AtanDown ^ 2) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P08AtanDown ^ 2)) = N3.frac (-144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P08AtanH2 = N3.frac (516151342284231062028422541656055707651169048129832291010551811811653) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b886b4d59140c479
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P08AtanH3 = N3.frac (3901653632994899129381153978867859203069344791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9843968abc48ca84
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-144945262926800183961 : Int) * (3901653632994899129381153978867859203069344791 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-565526211683750803783499753814436563269196400814745850138537097151 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH3) = N3.frac (-565526211683750803783499753814436563269196400814745850138537097151) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-565526211683750803783499753814436563269196400814745850138537097151 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (516151342284231062028422541656055707651169048129832291010551811811653 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH3)) = N3.frac (516151342284231062028422541656055707651169048129832291010551811811653) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (516151342284231062028422541656055707651169048129832291010551811811653 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (516151342284231062028422541656055707651169048129832291010551811811653 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH3)) = q11EdgeS001G017082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P08AtanDown ^ 2) 2 3 q11EdgeS001G017082P08AtanH3 q11EdgeS001G017082P08AtanH2 q11EdgeS001G017082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5d162148c83558f4 : q11EdgeS001G017082P08AtanH1 = N3.frac (48791737104496345324629503228397416034752261069401881049552062040244983292003545933287506761) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanH1_exact : hsum (-q11EdgeS001G017082P08AtanDown ^ 2) 1 5 = q11EdgeS001G017082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12039321531 : Int) * (12039321531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08AtanDown ^ 2) = (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) := pow_two q11EdgeS001G017082P08AtanDown
  have hBridge8 : (q11EdgeS001G017082P08AtanDown ^ 2) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P08AtanDown ^ 2)) = N3.frac (-144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P08AtanH1 = N3.frac (48791737104496345324629503228397416034752261069401881049552062040244983292003545933287506761) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5d162148c83558f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P08AtanH2 = N3.frac (516151342284231062028422541656055707651169048129832291010551811811653) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b886b4d59140c479
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-144945262926800183961 : Int) * (516151342284231062028422541656055707651169048129832291010551811811653 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-74813692017408708734990382984415321849565717728236660460022507448272244517247853083497533 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH2) = N3.frac (-74813692017408708734990382984415321849565717728236660460022507448272244517247853083497533) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-74813692017408708734990382984415321849565717728236660460022507448272244517247853083497533 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48791737104496345324629503228397416034752261069401881049552062040244983292003545933287506761 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH2)) = N3.frac (48791737104496345324629503228397416034752261069401881049552062040244983292003545933287506761) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48791737104496345324629503228397416034752261069401881049552062040244983292003545933287506761 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48791737104496345324629503228397416034752261069401881049552062040244983292003545933287506761 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH2)) = q11EdgeS001G017082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P08AtanDown ^ 2) 1 4 q11EdgeS001G017082P08AtanH2 q11EdgeS001G017082P08AtanH1 q11EdgeS001G017082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_febb84171b09970d : q11EdgeS001G017082P08AtanH0 = N3.frac (923532050778333833404700543569731991284746776026275258307574885763515467893519562094206809809866183122777434518133) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanH0_exact : hsum (-q11EdgeS001G017082P08AtanDown ^ 2) 0 6 = q11EdgeS001G017082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12039321531 : Int) * (12039321531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P08AtanDown ^ 2) = (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) := pow_two q11EdgeS001G017082P08AtanDown
  have hBridge8 : (q11EdgeS001G017082P08AtanDown ^ 2) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P08AtanDown ^ 2)) = N3.frac (-144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P08AtanH0 = N3.frac (923532050778333833404700543569731991284746776026275258307574885763515467893519562094206809809866183122777434518133) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_febb84171b09970d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P08AtanH1 = N3.frac (48791737104496345324629503228397416034752261069401881049552062040244983292003545933287506761) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5d162148c83558f4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-144945262926800183961 : Int) * (48791737104496345324629503228397416034752261069401881049552062040244983292003545933287506761 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-2357377054422178358448286908496238387842312055340767520067506853342618167663670656921883313345030360532610420107 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH1) = N3.frac (-2357377054422178358448286908496238387842312055340767520067506853342618167663670656921883313345030360532610420107) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-2357377054422178358448286908496238387842312055340767520067506853342618167663670656921883313345030360532610420107 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (923532050778333833404700543569731991284746776026275258307574885763515467893519562094206809809866183122777434518133 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH1)) = N3.frac (923532050778333833404700543569731991284746776026275258307574885763515467893519562094206809809866183122777434518133) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (923532050778333833404700543569731991284746776026275258307574885763515467893519562094206809809866183122777434518133 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (923532050778333833404700543569731991284746776026275258307574885763515467893519562094206809809866183122777434518133 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P08AtanDown ^ 2)) * q11EdgeS001G017082P08AtanH1)) = q11EdgeS001G017082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P08AtanDown ^ 2) 0 5 q11EdgeS001G017082P08AtanH1 q11EdgeS001G017082P08AtanH0 q11EdgeS001G017082P08AtanH1_exact hBridge33
theorem q11EdgeS001G017082P08AtanP0_exact : (q11EdgeS001G017082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G017082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ee34c7376947ccba : q11EdgeS001G017082P08AtanP1 = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanP1_exact : (q11EdgeS001G017082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G017082P08AtanP1 = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ee34c7376947ccba
  have hBridge2 : q11EdgeS001G017082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12039321531 : Int) * (12039321531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P08AtanDown ^ 2) = (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) := pow_two q11EdgeS001G017082P08AtanDown
  have hBridge10 : (q11EdgeS001G017082P08AtanDown ^ 2) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (144945262926800183961 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P08AtanP0 * (q11EdgeS001G017082P08AtanDown ^ 2)) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144945262926800183961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (144945262926800183961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P08AtanP0 * (q11EdgeS001G017082P08AtanDown ^ 2)) = q11EdgeS001G017082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P08AtanDown ^ 2) 0 q11EdgeS001G017082P08AtanP0 q11EdgeS001G017082P08AtanP1 q11EdgeS001G017082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_136b78b6a101a652 : q11EdgeS001G017082P08AtanP2 = N3.frac (21009129244919235830709266554143441649521) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanP2_exact : (q11EdgeS001G017082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G017082P08AtanP2 = N3.frac (21009129244919235830709266554143441649521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_136b78b6a101a652
  have hBridge2 : q11EdgeS001G017082P08AtanP1 = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ee34c7376947ccba
  have hBridge3 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12039321531 : Int) * (12039321531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P08AtanDown ^ 2) = (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) := pow_two q11EdgeS001G017082P08AtanDown
  have hBridge10 : (q11EdgeS001G017082P08AtanDown ^ 2) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144945262926800183961 : Int) * (144945262926800183961 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (21009129244919235830709266554143441649521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P08AtanP1 * (q11EdgeS001G017082P08AtanDown ^ 2)) = N3.frac (21009129244919235830709266554143441649521) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21009129244919235830709266554143441649521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (21009129244919235830709266554143441649521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P08AtanP1 * (q11EdgeS001G017082P08AtanDown ^ 2)) = q11EdgeS001G017082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P08AtanDown ^ 2) 1 q11EdgeS001G017082P08AtanP1 q11EdgeS001G017082P08AtanP2 q11EdgeS001G017082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_47215afdef3e261f : q11EdgeS001G017082P08AtanP3 = N3.frac (3045173762267945655373515079007049230959059807059732087532681) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanP3_exact : (q11EdgeS001G017082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G017082P08AtanP3 = N3.frac (3045173762267945655373515079007049230959059807059732087532681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_47215afdef3e261f
  have hBridge2 : q11EdgeS001G017082P08AtanP2 = N3.frac (21009129244919235830709266554143441649521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_136b78b6a101a652
  have hBridge3 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12039321531 : Int) * (12039321531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P08AtanDown ^ 2) = (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) := pow_two q11EdgeS001G017082P08AtanDown
  have hBridge10 : (q11EdgeS001G017082P08AtanDown ^ 2) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21009129244919235830709266554143441649521 : Int) * (144945262926800183961 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3045173762267945655373515079007049230959059807059732087532681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P08AtanP2 * (q11EdgeS001G017082P08AtanDown ^ 2)) = N3.frac (3045173762267945655373515079007049230959059807059732087532681) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3045173762267945655373515079007049230959059807059732087532681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3045173762267945655373515079007049230959059807059732087532681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P08AtanP2 * (q11EdgeS001G017082P08AtanDown ^ 2)) = q11EdgeS001G017082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P08AtanDown ^ 2) 2 q11EdgeS001G017082P08AtanP2 q11EdgeS001G017082P08AtanP3 q11EdgeS001G017082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8822ec845af08831 : q11EdgeS001G017082P08AtanP4 = N3.frac (441383511629720700283018364961351934019200111476582522719792246348085305399529441) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanP4_exact : (q11EdgeS001G017082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G017082P08AtanP4 = N3.frac (441383511629720700283018364961351934019200111476582522719792246348085305399529441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8822ec845af08831
  have hBridge2 : q11EdgeS001G017082P08AtanP3 = N3.frac (3045173762267945655373515079007049230959059807059732087532681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_47215afdef3e261f
  have hBridge3 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12039321531 : Int) * (12039321531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P08AtanDown ^ 2) = (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) := pow_two q11EdgeS001G017082P08AtanDown
  have hBridge10 : (q11EdgeS001G017082P08AtanDown ^ 2) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3045173762267945655373515079007049230959059807059732087532681 : Int) * (144945262926800183961 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (441383511629720700283018364961351934019200111476582522719792246348085305399529441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P08AtanP3 * (q11EdgeS001G017082P08AtanDown ^ 2)) = N3.frac (441383511629720700283018364961351934019200111476582522719792246348085305399529441) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (441383511629720700283018364961351934019200111476582522719792246348085305399529441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (441383511629720700283018364961351934019200111476582522719792246348085305399529441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P08AtanP3 * (q11EdgeS001G017082P08AtanDown ^ 2)) = q11EdgeS001G017082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P08AtanDown ^ 2) 3 q11EdgeS001G017082P08AtanP3 q11EdgeS001G017082P08AtanP4 q11EdgeS001G017082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3f2ea17a2e67bd39 : q11EdgeS001G017082P08AtanP5 = N3.frac (63976449144724233665122898997485941361142082292660258042809629132792683760591700986863294521635495801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanP5_exact : (q11EdgeS001G017082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G017082P08AtanP5 = N3.frac (63976449144724233665122898997485941361142082292660258042809629132792683760591700986863294521635495801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3f2ea17a2e67bd39
  have hBridge2 : q11EdgeS001G017082P08AtanP4 = N3.frac (441383511629720700283018364961351934019200111476582522719792246348085305399529441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8822ec845af08831
  have hBridge3 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12039321531 : Int) * (12039321531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P08AtanDown ^ 2) = (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) := pow_two q11EdgeS001G017082P08AtanDown
  have hBridge10 : (q11EdgeS001G017082P08AtanDown ^ 2) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (441383511629720700283018364961351934019200111476582522719792246348085305399529441 : Int) * (144945262926800183961 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (63976449144724233665122898997485941361142082292660258042809629132792683760591700986863294521635495801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P08AtanP4 * (q11EdgeS001G017082P08AtanDown ^ 2)) = N3.frac (63976449144724233665122898997485941361142082292660258042809629132792683760591700986863294521635495801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63976449144724233665122898997485941361142082292660258042809629132792683760591700986863294521635495801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (63976449144724233665122898997485941361142082292660258042809629132792683760591700986863294521635495801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P08AtanP4 * (q11EdgeS001G017082P08AtanDown ^ 2)) = q11EdgeS001G017082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P08AtanDown ^ 2) 4 q11EdgeS001G017082P08AtanP4 q11EdgeS001G017082P08AtanP5 q11EdgeS001G017082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bf3454d891cb3fe5 : q11EdgeS001G017082P08AtanP6 = N3.frac (9273083242405114802842439730840789172450968667152942384898776704925162432936553581557844539456428214386145864954243047761) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanP6_exact : (q11EdgeS001G017082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G017082P08AtanP6 = N3.frac (9273083242405114802842439730840789172450968667152942384898776704925162432936553581557844539456428214386145864954243047761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bf3454d891cb3fe5
  have hBridge2 : q11EdgeS001G017082P08AtanP5 = N3.frac (63976449144724233665122898997485941361142082292660258042809629132792683760591700986863294521635495801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3f2ea17a2e67bd39
  have hBridge3 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12039321531 : Int) * (12039321531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (144945262926800183961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P08AtanDown ^ 2) = (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanDown) := pow_two q11EdgeS001G017082P08AtanDown
  have hBridge10 : (q11EdgeS001G017082P08AtanDown ^ 2) = N3.frac (144945262926800183961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63976449144724233665122898997485941361142082292660258042809629132792683760591700986863294521635495801 : Int) * (144945262926800183961 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (9273083242405114802842439730840789172450968667152942384898776704925162432936553581557844539456428214386145864954243047761 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P08AtanP5 * (q11EdgeS001G017082P08AtanDown ^ 2)) = N3.frac (9273083242405114802842439730840789172450968667152942384898776704925162432936553581557844539456428214386145864954243047761) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9273083242405114802842439730840789172450968667152942384898776704925162432936553581557844539456428214386145864954243047761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (9273083242405114802842439730840789172450968667152942384898776704925162432936553581557844539456428214386145864954243047761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P08AtanP5 * (q11EdgeS001G017082P08AtanDown ^ 2)) = q11EdgeS001G017082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P08AtanDown ^ 2) 5 q11EdgeS001G017082P08AtanP5 q11EdgeS001G017082P08AtanP6 q11EdgeS001G017082P08AtanP5_exact hBridge19
def q11EdgeS001G017082P08AtanSeries : QI := ⟨((2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581 : Rat) / (5005 * 2 ^ 481)), ((2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G017082P08AtanShifted : QI := ⟨((2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581 : Rat) / (5005 * 2 ^ 481)), ((2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G017082P08AtanPositive : QI := ⟨((884151574699812989849197375554789516206508886129200326571681427141596427947639931872166953015561983633347702868028107788674564759370567086903214787670198264640321 : Rat) / (95462799072265625 * 2 ^ 481)), ((884151574700356708073100602779264054132173823077918956546941915040260618979139073186379270216545391657670332875101660759568168922215315715906080750895532025466047 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS001G017082P08AtanValue : QI := ⟨((1631039477339 : Rat) / 1099511627776), ((1631039477341 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_498667ebefd4be8d : q11EdgeS001G017082P08AtanSeries.lo = N3.frac (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9131ba9a1e577cd : q11EdgeS001G017082P08AtanSeries.hi = N3.frac (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanSeries_exact : atser q11EdgeS001G017082P08AtanRatio = q11EdgeS001G017082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082P08AtanRatio q11EdgeS001G017082P08AtanDown q11EdgeS001G017082P08AtanUp q11EdgeS001G017082P08AtanH0 q11EdgeS001G017082P08AtanP6 q11EdgeS001G017082P08AtanSeries
    q11EdgeS001G017082P08AtanDown_exact q11EdgeS001G017082P08AtanUp_exact q11EdgeS001G017082P08AtanH0_exact q11EdgeS001G017082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P08AtanDown = N3.frac (12039321531) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G017082P08AtanUp = N3.frac (96314572249) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082P08AtanH0 = N3.frac (923532050778333833404700543569731991284746776026275258307574885763515467893519562094206809809866183122777434518133) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_febb84171b09970d
  have hBridge7 : q11EdgeS001G017082P08AtanP6 = N3.frac (9273083242405114802842439730840789172450968667152942384898776704925162432936553581557844539456428214386145864954243047761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bf3454d891cb3fe5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (12039321531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12039321531 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (12039321531 : Int) * (923532050778333833404700543569731991284746776026275258307574885763515467893519562094206809809866183122777434518133 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (11118699303504179828814978290806477962573956212495970339074972942567557146861989279290475495710743954698843183915101236821623 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanH0) = N3.frac (11118699303504179828814978290806477962573956212495970339074972942567557146861989279290475495710743954698843183915101236821623) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12039321531 : Int) * (9273083242405114802842439730840789172450968667152942384898776704925162432936553581557844539456428214386145864954243047761 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (111641630739043190870387804652081357816920619116260791724514331639166741822525393091384522285828555237815009860050236654716068642091 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanP6) = N3.frac (111641630739043190870387804652081357816920619116260791724514331639166741822525393091384522285828555237815009860050236654716068642091) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (111641630739043190870387804652081357816920619116260791724514331639166741822525393091384522285828555237815009860050236654716068642091 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (111641630739043190870387804652081357816920619116260791724514331639166741822525393091384522285828555237815009860050236654716068642091 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanP6) / (13 : Rat)) = N3.frac (111641630739043190870387804652081357816920619116260791724514331639166741822525393091384522285828555237815009860050236654716068642091) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((11118699303504179828814978290806477962573956212495970339074972942567557146861989279290475495710743954698843183915101236821623 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (111641630739043190870387804652081357816920619116260791724514331639166741822525393091384522285828555237815009860050236654716068642091 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanH0) - ((q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanP6) / (13 : Rat))) = N3.frac (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((11118699303504179828814978290806477962573956212495970339074972942567557146861989279290475495710743954698843183915101236821623 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (111641630739043190870387804652081357816920619116260791724514331639166741822525393091384522285828555237815009860050236654716068642091 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2730341792046701777348152656252386187505205935769219416394929425450101054375071001953338249436879070692375819510433223175753050820102078045191732651 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanH0) + ((q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanP6) / (13 : Rat))) = N3.frac (2730341792046701777348152656252386187505205935769219416394929425450101054375071001953338249436879070692375819510433223175753050820102078045191732651) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((96314572249 : Int) * 137438953472 - (12039321531 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G017082P08AtanUp - q11EdgeS001G017082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2730341792046701777348152656252386187505205935769219416394929425450101054375071001953338249436879070692375819510433223175753050820102078045191732651 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanH0) + ((q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P08AtanUp - q11EdgeS001G017082P08AtanDown)) = N3.frac (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082P08AtanSeries.lo = N3.frac (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_498667ebefd4be8d
  have hBridge52 : q11EdgeS001G017082P08AtanSeries.hi = N3.frac (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e9131ba9a1e577cd
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanH0) - ((q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanP6) / (13 : Rat))) = q11EdgeS001G017082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanH0) + ((q11EdgeS001G017082P08AtanDown * q11EdgeS001G017082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P08AtanUp - q11EdgeS001G017082P08AtanDown)) = q11EdgeS001G017082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9928407c36976885 : q11EdgeS001G017082P08AtanShifted.lo = N3.frac (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53436e367218245c : q11EdgeS001G017082P08AtanShifted.hi = N3.frac (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanShifted_exact : atanS q11EdgeS001G017082P08AtanReduced = q11EdgeS001G017082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082P08AtanReduced q11EdgeS001G017082P08AtanRatio q11EdgeS001G017082P08AtanIndex q11EdgeS001G017082P08AtanSeries q11EdgeS001G017082P08AtanShifted
    q11EdgeS001G017082P08AtanIndex_exact q11EdgeS001G017082P08AtanRatio_exact q11EdgeS001G017082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P08AtanSeries.lo = N3.frac (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_498667ebefd4be8d
  have hBridge5 : q11EdgeS001G017082P08AtanSeries.hi = N3.frac (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e9131ba9a1e577cd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082P08AtanSeries.lo) = N3.frac (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082P08AtanSeries.hi) = N3.frac (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082P08AtanShifted.lo = N3.frac (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9928407c36976885
  have hBridge17 : q11EdgeS001G017082P08AtanShifted.hi = N3.frac (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_53436e367218245c
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082P08AtanSeries.lo) = q11EdgeS001G017082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082P08AtanSeries.hi) = q11EdgeS001G017082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b88a79e3c5a52a6b : q11EdgeS001G017082P08AtanPositive.lo = N3.frac (884151574699812989849197375554789516206508886129200326571681427141596427947639931872166953015561983633347702868028107788674564759370567086903214787670198264640321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7e27e5e24274d35 : q11EdgeS001G017082P08AtanPositive.hi = N3.frac (884151574700356708073100602779264054132173823077918956546941915040260618979139073186379270216545391657670332875101660759568168922215315715906080750895532025466047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P08AtanPositive_exact : atanP q11EdgeS001G017082P08AtanMagnitude = q11EdgeS001G017082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082P08AtanMagnitude q11EdgeS001G017082P08AtanReduced q11EdgeS001G017082P08AtanShifted q11EdgeS001G017082P08AtanPositive
    q11EdgeS001G017082P08AtanReduced_exact q11EdgeS001G017082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P08AtanMagnitude = N3.frac (206013053820587380577) (18046247675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18046247675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18046247674999999999 rfl
  have hInt7 : (1 : Int) * 18046247675000000000 < (206013053820587380577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187966806145587380576 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082P08AtanShifted.lo = N3.frac (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9928407c36976885
  have hBridge24 : q11EdgeS001G017082P08AtanShifted.hi = N3.frac (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_53436e367218245c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (2730341792075122307153617597558631231712076738069531721162429635541576510991470217867459785423188337948800715179430226461998068168206302116685610411 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (884151574699812989849197375554789516206508886129200326571681427141596427947639931872166953015561983633347702868028107788674564759370567086903214787670198264640321 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P08AtanShifted.hi) = N3.frac (884151574699812989849197375554789516206508886129200326571681427141596427947639931872166953015561983633347702868028107788674564759370567086903214787670198264640321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (2730341792046615813292483592995415988895623833123700387518209904640473178339708843562134904884198704610215731522900105618160812137877946672337322581 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (884151574700356708073100602779264054132173823077918956546941915040260618979139073186379270216545391657670332875101660759568168922215315715906080750895532025466047 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P08AtanShifted.lo) = N3.frac (884151574700356708073100602779264054132173823077918956546941915040260618979139073186379270216545391657670332875101660759568168922215315715906080750895532025466047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082P08AtanPositive.lo = N3.frac (884151574699812989849197375554789516206508886129200326571681427141596427947639931872166953015561983633347702868028107788674564759370567086903214787670198264640321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b88a79e3c5a52a6b
  have hBridge46 : q11EdgeS001G017082P08AtanPositive.hi = N3.frac (884151574700356708073100602779264054132173823077918956546941915040260618979139073186379270216545391657670332875101660759568168922215315715906080750895532025466047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b7e27e5e24274d35
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (884151574699812989849197375554789516206508886129200326571681427141596427947639931872166953015561983633347702868028107788674564759370567086903214787670198264640321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (884151574699812989849197375554789516206508886129200326571681427141596427947639931872166953015561983633347702868028107788674564759370567086903214787670198264640321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P08AtanShifted.hi) = q11EdgeS001G017082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (884151574700356708073100602779264054132173823077918956546941915040260618979139073186379270216545391657670332875101660759568168922215315715906080750895532025466047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (884151574700356708073100602779264054132173823077918956546941915040260618979139073186379270216545391657670332875101660759568168922215315715906080750895532025466047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P08AtanShifted.lo) = q11EdgeS001G017082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082P08AtanValue_exact : atanI q11EdgeS001G017082P08AtanArgument = q11EdgeS001G017082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082P08AtanArgument q11EdgeS001G017082P08AtanMagnitude q11EdgeS001G017082P08AtanPositive q11EdgeS001G017082P08AtanValue
    q11EdgeS001G017082P08AtanMagnitude_exact q11EdgeS001G017082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P08AtanArgument = N3.frac (206013053820587380577) (18046247675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18046247675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18046247674999999999 rfl
  have hInt7 : (0 : Int) * 18046247675000000000 ≤ (206013053820587380577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206013053820587380577 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P08AtanPositive.lo = N3.frac (884151574699812989849197375554789516206508886129200326571681427141596427947639931872166953015561983633347702868028107788674564759370567086903214787670198264640321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b88a79e3c5a52a6b
  have hBridge10 : q11EdgeS001G017082P08AtanPositive.hi = N3.frac (884151574700356708073100602779264054132173823077918956546941915040260618979139073186379270216545391657670332875101660759568168922215315715906080750895532025466047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b7e27e5e24274d35
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1631039477339 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (884151574699812989849197375554789516206508886129200326571681427141596427947639931872166953015561983633347702868028107788674564759370567086903214787670198264640321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 388939239745032524208703499127123704788497215542768558159885989954679906358413140551905959688705047746231492379086816040884886874623821895241108599329765873156096 rfl
  have hInt13 : (884151574699812989849197375554789516206508886129200326571681427141596427947639931872166953015561983633347702868028107788674564759370567086903214787670198264640321 : Int) * 1099511627776 < ((1631039477339 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 207082469480871601694040570358151463068548290134957447777693377985268578168904933815698564764754780274052541978466290175229810325191465426154091400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS001G017082P08AtanPositive.lo) = N3.frac (1631039477339) 1099511627776 := root129_rdn_cert (1631039477339 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1631039477341 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (884151574700356708073100602779264054132173823077918956546941915040260618979139073186379270216545391657670332875101660759568168922215315715906080750895532025466047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 390742039934441396187557170555149848585479191380328211298521039060572777766931835106412540026200338596772079208521172221609533523294013568878787045711621990121471 rfl
  have hInt17 : (884151574700356708073100602779264054132173823077918956546941915040260618979139073186379270216545391657670332875101660759568168922215315715906080750895532025466047 : Int) * 1099511627776 ≤ (1631039477341 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 205279669291462729715186898930125319271566314297397794639058328879375706760386239261191984427259489423511955149031933994505163676521273752516412954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS001G017082P08AtanPositive.hi) = N3.frac (1631039477341) 1099511627776 := root129_rup_cert (1631039477341 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082P08AtanValue.lo = N3.frac (1631039477339) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G017082P08AtanValue.hi = N3.frac (1631039477341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1631039477339 : Int) * 1099511627776 = (1631039477339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082P08AtanPositive.lo) = q11EdgeS001G017082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1631039477341 : Int) * 1099511627776 = (1631039477341 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082P08AtanPositive.hi) = q11EdgeS001G017082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082P08 : EV := ⟨⟨((-918147641601 : Rat) / 1099511627776), ((-918147639567 : Rat) / 1099511627776)⟩, ⟨((159239261111 : Rat) / 1099511627776), ((39809815719 : Rat) / 274877906944)⟩, ⟨((1631039477339 : Rat) / 1099511627776), ((1631039477341 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G017082P08AtU_exact : edge q11EdgeS001G017082P08U q11EdgeS001G017082Y = q11EdgeS001G017082P08 := by
  refine q11Edge082_exact q11EdgeS001G017082P08U q11EdgeS001G017082Y q11EdgeS001G017082P08LogArgument q11EdgeS001G017082P08AtanArgument q11EdgeS001G017082P08LogValue q11EdgeS001G017082P08AtanValue q11EdgeS001G017082P08
    q11EdgeS001G017082P08LogArgument_exact q11EdgeS001G017082P08AtanArgument_exact q11EdgeS001G017082P08LogValue_exact q11EdgeS001G017082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P08U = N3.frac (1442091376744111664039) (1252434383128044805000) := rfl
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
  have hInt18 : (0 : Int) * 1252434383128044805000 ≤ (1442091376744111664039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1442091376744111664039 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082P08LogValue.lo = N3.frac (159239261111) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G017082P08LogValue.hi = N3.frac (39809815719) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159239261111 : Int) * (1099511627776 : Int) = (159239261111 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.lo) = N3.frac (159239261111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (39809815719 : Int) * (274877906944 : Int) = (39809815719 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.hi) = N3.frac (39809815719) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082P08AtanValue.lo = N3.frac (1631039477339) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G017082P08AtanValue.hi = N3.frac (1631039477341) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159239261111 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940272366665 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.lo) - (1 : Rat)) = N3.frac (-940272366665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (275413233455149394836362100736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1442091376744111664039 : Int) * (-940272366665 : Int) * (275413233455149394836362100736000 : Int) = (-271191734351674803289796380571987 : Int) * 1252434383128044805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.lo) - (1 : Rat))) = N3.frac (-271191734351674803289796380571987) (275413233455149394836362100736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (1631039477339 : Int) * (4303331772736709294318157824 : Int) = (643871864469796898618046875 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082P08AtanValue.lo) = N3.frac (643871864469796898618046875) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (275413233455149394836362100736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (275413233455149394836362100736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-271191734351674803289796380571987 : Int) * 4303331772736709294318157824 + (643871864469796898618046875 : Int) * 275413233455149394836362100736000) * (275413233455149394836362100736000 : Int) = (-229983935025607801778241380571987 : Int) * 275413233455149394836362100736000 * 4303331772736709294318157824 := rfl
  have hBridge57 : ((q11EdgeS001G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P08AtanValue.lo)) = N3.frac (-229983935025607801778241380571987) (275413233455149394836362100736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((39809815719 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235068091225 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.hi) - (1 : Rat)) = N3.frac (-235068091225) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13770661672757469741818105036800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1442091376744111664039 : Int) * (-235068091225 : Int) * (13770661672757469741818105036800 : Int) = (-13559586692130827364956248158311 : Int) * 1252434383128044805000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.hi) - (1 : Rat))) = N3.frac (-13559586692130827364956248158311) (13770661672757469741818105036800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (1631039477341 : Int) * (4303331772736709294318157824 : Int) = (643871864470586421953828125 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082P08AtanValue.hi) = N3.frac (643871864470586421953828125) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13770661672757469741818105036800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13770661672757469741818105036800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13559586692130827364956248158311 : Int) * 4303331772736709294318157824 + (643871864470586421953828125 : Int) * 13770661672757469741818105036800) * (13770661672757469741818105036800 : Int) = (-11499196725824950814703998158311 : Int) * 13770661672757469741818105036800 * 4303331772736709294318157824 := rfl
  have hBridge77 : ((q11EdgeS001G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P08AtanValue.hi)) = N3.frac (-11499196725824950814703998158311) (13770661672757469741818105036800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (275413233455149394836362100736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-918147641601 : Int) * 275413233455149394836362100736000 ≤ (-229983935025607801778241380571987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215195101168902377869458001625088 rfl
  have hInt80 : (-229983935025607801778241380571987 : Int) * 1099511627776 < ((-918147641601 : Int)+1) * 275413233455149394836362100736000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60218132286247016966904099110911 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P08AtanValue.lo))) = N3.frac (-918147641601) 1099511627776 := root129_rdn_cert (-918147641601 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13770661672757469741818105036800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-918147639567 : Int)-1) * 13770661672757469741818105036800 < (-11499196725824950814703998158311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3556046480145149684778023256063 rfl
  have hInt84 : (-11499196725824950814703998158311 : Int) * 1099511627776 ≤ (-918147639567 : Int) * 13770661672757469741818105036800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10214615192612320057040081780736 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P08AtanValue.hi))) = N3.frac (-918147639567) 1099511627776 := root129_rup_cert (-918147639567 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082P08.g.lo = N3.frac (-918147641601) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-918147641601 : Int) * 1099511627776 = (-918147641601 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P08AtanValue.lo))) = q11EdgeS001G017082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082P08.g.hi = N3.frac (-918147639567) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-918147639567 : Int) * 1099511627776 = (-918147639567 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P08AtanValue.hi))) = q11EdgeS001G017082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082P08.l.lo = N3.frac (159239261111) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159239261111 : Int) * 1099511627776 = (159239261111 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.lo) = q11EdgeS001G017082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082P08.l.hi = N3.frac (39809815719) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (39809815719 : Int) * 274877906944 = (39809815719 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P08LogValue.hi) = q11EdgeS001G017082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082P08.a.lo = N3.frac (1631039477339) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1631039477339 : Int) * 1099511627776 = (1631039477339 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G017082P08AtanValue.lo = q11EdgeS001G017082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082P08.a.hi = N3.frac (1631039477341) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1631039477341 : Int) * 1099511627776 = (1631039477341 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G017082P08AtanValue.hi = q11EdgeS001G017082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082P08_exact : edge (q11EdgeS001G017082X - pinnedEdge 8) q11EdgeS001G017082Y = q11EdgeS001G017082P08 := by
  rw [q11EdgeS001G017082P08U_exact]
  exact q11EdgeS001G017082P08AtU_exact

end Li2Lean.P0.Q11Data
end
