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
def q11EdgeS001G017082P01U : Rat := ((1268985730990575434207 : Rat) / 626217191564022402500)
def q11EdgeS001G017082P01LogArgument : Rat := ((1614314206883241257569619673074386585718849 : Rat) / 392147971010331530427364025521872006250000)
def q11EdgeS001G017082P01AtanArgument : Rat := ((181283675855796490601 : Rat) / 9023123837500000000)
theorem q11EdgeS001G017082P01U_exact : q11EdgeS001G017082X - pinnedEdge 1 = q11EdgeS001G017082P01U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 32 - (12 : Int) * 1252434383128044805000) * (626217191564022402500 : Int) = (1268985730990575434207 : Int) * 1252434383128044805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G017082X - pinnedEdge 1) = N3.frac (1268985730990575434207) (626217191564022402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082P01U = N3.frac (1268985730990575434207) (626217191564022402500) := rfl
  have hInt9 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1268985730990575434207 : Int) * 626217191564022402500 = (1268985730990575434207 : Int) * 626217191564022402500 := rfl
  have hBridge12 : (q11EdgeS001G017082X - pinnedEdge 1) = q11EdgeS001G017082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082P01LogArgument_exact : q11EdgeS001G017082P01U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082P01LogArgument := by
  have hBridge1 : q11EdgeS001G017082P01U = N3.frac (1268985730990575434207) (626217191564022402500) := rfl
  have hInt2 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268985730990575434207 : Int) * (1268985730990575434207 : Int) * (392147971010331530427364025521872006250000 : Int) = (1610324785457685081975713423074386585718849 : Int) * 626217191564022402500 * 626217191564022402500 := rfl
  have hBridge6 : (q11EdgeS001G017082P01U * q11EdgeS001G017082P01U) = N3.frac (1610324785457685081975713423074386585718849) (392147971010331530427364025521872006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01U ^ 2) = (q11EdgeS001G017082P01U * q11EdgeS001G017082P01U) := pow_two q11EdgeS001G017082P01U
  have hBridge8 : (q11EdgeS001G017082P01U ^ 2) = N3.frac (1610324785457685081975713423074386585718849) (392147971010331530427364025521872006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt10 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25264746745000000 : Int) * (25264746745000000 : Int) * (62743675361653044868378244083499521 : Int) = (638307428088988095025000000000000 : Int) * 250486876625608961 * 250486876625608961 := rfl
  have hBridge14 : (q11EdgeS001G017082Y * q11EdgeS001G017082Y) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G017082Y ^ 2) = (q11EdgeS001G017082Y * q11EdgeS001G017082Y) := pow_two q11EdgeS001G017082Y
  have hBridge16 : (q11EdgeS001G017082Y ^ 2) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := hBridge15.trans hBridge14
  have hInt17 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1610324785457685081975713423074386585718849 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 392147971010331530427364025521872006250000) * (392147971010331530427364025521872006250000 : Int) = (1614314206883241257569619673074386585718849 : Int) * 392147971010331530427364025521872006250000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082P01U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (1614314206883241257569619673074386585718849) (392147971010331530427364025521872006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082P01LogArgument = N3.frac (1614314206883241257569619673074386585718849) (392147971010331530427364025521872006250000) := rfl
  have hInt23 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1614314206883241257569619673074386585718849 : Int) * 392147971010331530427364025521872006250000 = (1614314206883241257569619673074386585718849 : Int) * 392147971010331530427364025521872006250000 := rfl
  have hBridge26 : ((q11EdgeS001G017082P01U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082P01AtanArgument_exact : q11EdgeS001G017082P01U / q11EdgeS001G017082Y = q11EdgeS001G017082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G017082P01U = N3.frac (1268985730990575434207) (626217191564022402500) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9023123837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1268985730990575434207 : Int) * 250486876625608961 * (9023123837500000000 : Int) = (181283675855796490601 : Int) * 626217191564022402500 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082P01U / q11EdgeS001G017082Y) = N3.frac (181283675855796490601) (9023123837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082P01AtanArgument = N3.frac (181283675855796490601) (9023123837500000000) := rfl
  have hInt10 : (9023123837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9023123837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (181283675855796490601 : Int) * 9023123837500000000 = (181283675855796490601 : Int) * 9023123837500000000 := rfl
  have hBridge13 : (q11EdgeS001G017082P01U / q11EdgeS001G017082Y) = q11EdgeS001G017082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082P01LogK : Int := 2
def q11EdgeS001G017082P01LogDown : Rat := ((1131560898287 : Rat) / 1099511627776)
def q11EdgeS001G017082P01LogUp : Rat := ((70722556143 : Rat) / 68719476736)
def q11EdgeS001G017082P01LogY : Rat := ((32049270511 : Rat) / 2231072526063)
theorem q11EdgeS001G017082P01LogK_exact : logRed q11EdgeS001G017082P01LogArgument = q11EdgeS001G017082P01LogK := by
  have hBridge1 : q11EdgeS001G017082P01LogArgument = N3.frac (1614314206883241257569619673074386585718849) (392147971010331530427364025521872006250000) := rfl
  have hInt2 : (392147971010331530427364025521872006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-177681308665879205473808452251341678916351 : Int) * 1614314206883241257569619673074386585718849 + (731441909894207401218729236161317545485228 : Int) * 392147971010331530427364025521872006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082P01LogArgument.num = (1614314206883241257569619673074386585718849 : Int) ∧ q11EdgeS001G017082P01LogArgument.den = (392147971010331530427364025521872006250000 : Nat) := N3.canonical hInt2 (-177681308665879205473808452251341678916351) (731441909894207401218729236161317545485228) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1614314206883241257569619673074386585718849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1614314206883241257569619673074386585718849 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1614314206883241257569619673074386585718849 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 392147971010331530427364025521872006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (392147971010331530427364025521872006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 392147971010331530427364025521872006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1614314206883241257569619673074386585718849 : Int) * 1 * (1568591884041326121709456102087488025000000 : Int) = (1614314206883241257569619673074386585718849 : Int) * 392147971010331530427364025521872006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082P01LogArgument / pow2z (2 : Int)) = N3.frac (1614314206883241257569619673074386585718849) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1614314206883241257569619673074386585718849 : Int) * 3 ≤ (4 : Int) * 1568591884041326121709456102087488025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1431424915515580714128965389126792342843453 rfl
  have hBridge42 : (q11EdgeS001G017082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt45 : (2 : Int) * 1568591884041326121709456102087488025000000 ≤ (1614314206883241257569619673074386585718849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1705758852567071529289946815048183707156547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G017082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G017082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1614314206883241257569619673074386585718849 : Int) - (Nat.log2 392147971010331530427364025521872006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G017082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G017082P01LogDown_exact : rdn (q11EdgeS001G017082P01LogArgument / pow2z q11EdgeS001G017082P01LogK) = q11EdgeS001G017082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G017082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P01LogArgument = N3.frac (1614314206883241257569619673074386585718849) (392147971010331530427364025521872006250000) := rfl
  have hInt10 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1614314206883241257569619673074386585718849 : Int) * 1 * (1568591884041326121709456102087488025000000 : Int) = (1614314206883241257569619673074386585718849 : Int) * 392147971010331530427364025521872006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P01LogArgument / pow2z q11EdgeS001G017082P01LogK) = N3.frac (1614314206883241257569619673074386585718849) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1568591884041326121709456102087488025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1131560898287 : Int) * 1568591884041326121709456102087488025000000 ≤ (1614314206883241257569619673074386585718849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 614292573023769486940227764075105900149824 rfl
  have hInt18 : (1614314206883241257569619673074386585718849 : Int) * 1099511627776 < ((1131560898287 : Int)+1) * 1568591884041326121709456102087488025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954299311017556634769228338012382124850175 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082P01LogArgument / pow2z q11EdgeS001G017082P01LogK)) = N3.frac (1131560898287) 1099511627776 := root129_rdn_cert (1131560898287 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P01LogDown = N3.frac (1131560898287) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131560898287 : Int) * 1099511627776 = (1131560898287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082P01LogArgument / pow2z q11EdgeS001G017082P01LogK)) = q11EdgeS001G017082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P01LogUp_exact : rup (q11EdgeS001G017082P01LogArgument / pow2z q11EdgeS001G017082P01LogK) = q11EdgeS001G017082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G017082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P01LogArgument = N3.frac (1614314206883241257569619673074386585718849) (392147971010331530427364025521872006250000) := rfl
  have hInt10 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1614314206883241257569619673074386585718849 : Int) * 1 * (1568591884041326121709456102087488025000000 : Int) = (1614314206883241257569619673074386585718849 : Int) * 392147971010331530427364025521872006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P01LogArgument / pow2z q11EdgeS001G017082P01LogK) = N3.frac (1614314206883241257569619673074386585718849) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1568591884041326121709456102087488025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1131560898288 : Int)-1) * 1568591884041326121709456102087488025000000 < (1614314206883241257569619673074386585718849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614292573023769486940227764075105900149823 rfl
  have hInt18 : (1614314206883241257569619673074386585718849 : Int) * 1099511627776 ≤ (1131560898288 : Int) * 1568591884041326121709456102087488025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954299311017556634769228338012382124850176 rfl
  have hBridge19 : (rup (q11EdgeS001G017082P01LogArgument / pow2z q11EdgeS001G017082P01LogK)) = N3.frac (1131560898288) 1099511627776 := root129_rup_cert (1131560898288 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P01LogUp = N3.frac (70722556143) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131560898288 : Int) * 68719476736 = (70722556143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082P01LogArgument / pow2z q11EdgeS001G017082P01LogK)) = q11EdgeS001G017082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P01LogY_exact : logCoordinate q11EdgeS001G017082P01LogDown = q11EdgeS001G017082P01LogY := by
  have hBridge1 : q11EdgeS001G017082P01LogDown = N3.frac (1131560898287) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1131560898287 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (32049270511 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082P01LogDown - (1 : Rat)) = N3.frac (32049270511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1131560898287 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2231072526063 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082P01LogDown + (1 : Rat)) = N3.frac (2231072526063) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32049270511 : Int) * 1099511627776 * (2231072526063 : Int) = (32049270511 : Int) * 1099511627776 * (2231072526063 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082P01LogDown - (1 : Rat)) / (q11EdgeS001G017082P01LogDown + (1 : Rat))) = N3.frac (32049270511) (2231072526063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082P01LogDown = ((q11EdgeS001G017082P01LogDown - (1 : Rat)) / (q11EdgeS001G017082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082P01LogDown = N3.frac (32049270511) (2231072526063) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt23 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32049270511 : Int) * 2231072526063 = (32049270511 : Int) * 2231072526063 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082P01LogDown = q11EdgeS001G017082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082P01LogH0 : Rat := ((392198774568868991443463654638416979674105367635554189448284549297650513294073017587294063303657834187170120435167658105674116 : Rat) / 392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955)
def q11EdgeS001G017082P01LogH1 : Rat := ((26265247715766492172670174235129751920748294401215582384177013536753529868884677660307434204650545241 : Rat) / 78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195)
def q11EdgeS001G017082P01LogH2 : Rat := ((3166034317604570524080032144263338978233967582887901709977177618207037159456 : Rat) / 15827838279333587730884810414737054417257028194734974199160894481475715310155)
def q11EdgeS001G017082P01LogH3 : Rat := ((90864845426940097741082024462505347897173251500285 : Rat) / 635951832974656627221254740369192957175779809117999)
def q11EdgeS001G017082P01LogH4 : Rat := ((2028287969768410342403324 : Rat) / 18251510260694831319026553)
def q11EdgeS001G017082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P01LogP1 : Rat := ((1027155740287254201121 : Rat) / 4977684616553135814279969)
def q11EdgeS001G017082P01LogP2 : Rat := ((1055048914805057203123614145141663917656641 : Rat) / 24777344141869738722906028845552972357497914640961)
def q11EdgeS001G017082P01LogP3 : Rat := ((1083699549125852720382670895061433613244830164308469536835294561 : Rat) / 123333804774027956344556964270678346108496323595337461292162814141369210209)
def q11EdgeS001G017082P01LogP4 : Rat := ((1113128212631328852375010123474717909846497465384207788807266827139717561676771402881 : Rat) / 613916782724646659182149478066000077119645468889863482552058321795957770554531944819837321539003521)
def q11EdgeS001G017082P01LogP5 : Rat := ((1143356033279960690009263271670786522502650052298626864784983834911445993324603740766106701497120092829601 : Rat) / 3055884125212267598959316834213293442877552147473477902856481463588450252023649710430463886798648824707854416411154370770849)
def q11EdgeS001G017082P01LogP6 : Rat := ((1174404712775576473654086020014722614096794739865067208660570941605583562677754784144773842282889657871257156007704395636182721 : Rat) / 15211227400038041115759567399321073850694780189121293086393825877576927909302179081813576285499827862536248638615514319806927253223189847116429823681)
theorem q11EdgeS001G017082P01LogH6_exact : hsum (q11EdgeS001G017082P01LogY ^ 2) 6 0 = q11EdgeS001G017082P01LogH6 := by
  have hBridge1 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt2 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge6 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge8 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082P01LogH5_exact : hsum (q11EdgeS001G017082P01LogY ^ 2) 5 1 = q11EdgeS001G017082P01LogH5 := by
  have hBridge1 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt2 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge6 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge8 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1027155740287254201121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4977684616553135814279969 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH6)) = q11EdgeS001G017082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P01LogY ^ 2) 5 0 q11EdgeS001G017082P01LogH6 q11EdgeS001G017082P01LogH5 q11EdgeS001G017082P01LogH6_exact hBridge32
theorem q11EdgeS001G017082P01LogH4_exact : hsum (q11EdgeS001G017082P01LogY ^ 2) 4 2 = q11EdgeS001G017082P01LogH4 := by
  have hBridge1 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt2 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge6 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge8 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P01LogH4 = N3.frac (2028287969768410342403324) (18251510260694831319026553) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54754530782084493957079659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1027155740287254201121 : Int) * (1 : Int) * (54754530782084493957079659 : Int) = (1027155740287254201121 : Int) * 4977684616553135814279969 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH5) = N3.frac (1027155740287254201121) (54754530782084493957079659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54754530782084493957079659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18251510260694831319026553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54754530782084493957079659 + (1027155740287254201121 : Int) * 9) * (18251510260694831319026553 : Int) = (2028287969768410342403324 : Int) * 9 * 54754530782084493957079659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH5)) = N3.frac (2028287969768410342403324) (18251510260694831319026553) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18251510260694831319026553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18251510260694831319026553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2028287969768410342403324 : Int) * 18251510260694831319026553 = (2028287969768410342403324 : Int) * 18251510260694831319026553 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH5)) = q11EdgeS001G017082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P01LogY ^ 2) 4 1 q11EdgeS001G017082P01LogH5 q11EdgeS001G017082P01LogH4 q11EdgeS001G017082P01LogH5_exact hBridge32
theorem q11EdgeS001G017082P01LogH3_exact : hsum (q11EdgeS001G017082P01LogY ^ 2) 3 3 = q11EdgeS001G017082P01LogH3 := by
  have hBridge1 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt2 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge6 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge8 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P01LogH3 = N3.frac (90864845426940097741082024462505347897173251500285) (635951832974656627221254740369192957175779809117999) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P01LogH4 = N3.frac (2028287969768410342403324) (18251510260694831319026553) := rfl
  have hInt19 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18251510260694831319026553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90850261853522375317322105767027565310825687016857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1027155740287254201121 : Int) * (2028287969768410342403324 : Int) * (90850261853522375317322105767027565310825687016857 : Int) = (2083367631103203394274099353968940906794926204 : Int) * 4977684616553135814279969 * 18251510260694831319026553 := rfl
  have hBridge23 : ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH4) = N3.frac (2083367631103203394274099353968940906794926204) (90850261853522375317322105767027565310825687016857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90850261853522375317322105767027565310825687016857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (635951832974656627221254740369192957175779809117999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90850261853522375317322105767027565310825687016857 + (2083367631103203394274099353968940906794926204 : Int) * 7) * (635951832974656627221254740369192957175779809117999 : Int) = (90864845426940097741082024462505347897173251500285 : Int) * 7 * 90850261853522375317322105767027565310825687016857 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH4)) = N3.frac (90864845426940097741082024462505347897173251500285) (635951832974656627221254740369192957175779809117999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (635951832974656627221254740369192957175779809117999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (635951832974656627221254740369192957175779809117999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90864845426940097741082024462505347897173251500285 : Int) * 635951832974656627221254740369192957175779809117999 = (90864845426940097741082024462505347897173251500285 : Int) * 635951832974656627221254740369192957175779809117999 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH4)) = q11EdgeS001G017082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P01LogY ^ 2) 3 2 q11EdgeS001G017082P01LogH4 q11EdgeS001G017082P01LogH3 q11EdgeS001G017082P01LogH4_exact hBridge32
theorem q11EdgeS001G017082P01LogH2_exact : hsum (q11EdgeS001G017082P01LogY ^ 2) 2 4 = q11EdgeS001G017082P01LogH2 := by
  have hBridge1 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt2 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge6 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge8 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P01LogH2 = N3.frac (3166034317604570524080032144263338978233967582887901709977177618207037159456) (15827838279333587730884810414737054417257028194734974199160894481475715310155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P01LogH3 = N3.frac (90864845426940097741082024462505347897173251500285) (635951832974656627221254740369192957175779809117999) := rfl
  have hInt19 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (635951832974656627221254740369192957175779809117999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3165567655866717546176962082947410883451405638946994839832178896295143062031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1027155740287254201121 : Int) * (90864845426940097741082024462505347897173251500285 : Int) * (3165567655866717546176962082947410883451405638946994839832178896295143062031 : Int) = (93332347570595580614012263185618956512388788181374028999744382378819485 : Int) * 4977684616553135814279969 * 635951832974656627221254740369192957175779809117999 := rfl
  have hBridge23 : ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH3) = N3.frac (93332347570595580614012263185618956512388788181374028999744382378819485) (3165567655866717546176962082947410883451405638946994839832178896295143062031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3165567655866717546176962082947410883451405638946994839832178896295143062031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15827838279333587730884810414737054417257028194734974199160894481475715310155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3165567655866717546176962082947410883451405638946994839832178896295143062031 + (93332347570595580614012263185618956512388788181374028999744382378819485 : Int) * 5) * (15827838279333587730884810414737054417257028194734974199160894481475715310155 : Int) = (3166034317604570524080032144263338978233967582887901709977177618207037159456 : Int) * 5 * 3165567655866717546176962082947410883451405638946994839832178896295143062031 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH3)) = N3.frac (3166034317604570524080032144263338978233967582887901709977177618207037159456) (15827838279333587730884810414737054417257028194734974199160894481475715310155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15827838279333587730884810414737054417257028194734974199160894481475715310155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15827838279333587730884810414737054417257028194734974199160894481475715310155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3166034317604570524080032144263338978233967582887901709977177618207037159456 : Int) * 15827838279333587730884810414737054417257028194734974199160894481475715310155 = (3166034317604570524080032144263338978233967582887901709977177618207037159456 : Int) * 15827838279333587730884810414737054417257028194734974199160894481475715310155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH3)) = q11EdgeS001G017082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P01LogY ^ 2) 2 3 q11EdgeS001G017082P01LogH3 q11EdgeS001G017082P01LogH2 q11EdgeS001G017082P01LogH3_exact hBridge32
theorem q11EdgeS001G017082P01LogH1_exact : hsum (q11EdgeS001G017082P01LogY ^ 2) 1 5 = q11EdgeS001G017082P01LogH1 := by
  have hBridge1 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt2 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge6 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge8 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P01LogH1 = N3.frac (26265247715766492172670174235129751920748294401215582384177013536753529868884677660307434204650545241) (78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P01LogH2 = N3.frac (3166034317604570524080032144263338978233967582887901709977177618207037159456) (15827838279333587730884810414737054417257028194734974199160894481475715310155) := rfl
  have hInt19 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15827838279333587730884810414737054417257028194734974199160894481475715310155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1027155740287254201121 : Int) * (3166034317604570524080032144263338978233967582887901709977177618207037159456 : Int) * (78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195 : Int) = (3252010323273974322668784528637510630127120926977852783407548815336350718588909681059894370950176 : Int) * 4977684616553135814279969 * 15827838279333587730884810414737054417257028194734974199160894481475715310155 := rfl
  have hBridge23 : ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH2) = N3.frac (3252010323273974322668784528637510630127120926977852783407548815336350718588909681059894370950176) (78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195 + (3252010323273974322668784528637510630127120926977852783407548815336350718588909681059894370950176 : Int) * 3) * (78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195 : Int) = (26265247715766492172670174235129751920748294401215582384177013536753529868884677660307434204650545241 : Int) * 3 * 78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH2)) = N3.frac (26265247715766492172670174235129751920748294401215582384177013536753529868884677660307434204650545241) (78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26265247715766492172670174235129751920748294401215582384177013536753529868884677660307434204650545241 : Int) * 78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195 = (26265247715766492172670174235129751920748294401215582384177013536753529868884677660307434204650545241 : Int) * 78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH2)) = q11EdgeS001G017082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P01LogY ^ 2) 1 4 q11EdgeS001G017082P01LogH2 q11EdgeS001G017082P01LogH1 q11EdgeS001G017082P01LogH2_exact hBridge32
theorem q11EdgeS001G017082P01LogH0_exact : hsum (q11EdgeS001G017082P01LogY ^ 2) 0 6 = q11EdgeS001G017082P01LogH0 := by
  have hBridge1 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt2 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge6 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge8 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P01LogH0 = N3.frac (392198774568868991443463654638416979674105367635554189448284549297650513294073017587294063303657834187170120435167658105674116) (392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P01LogH1 = N3.frac (26265247715766492172670174235129751920748294401215582384177013536753529868884677660307434204650545241) (78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195) := rfl
  have hInt19 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1027155740287254201121 : Int) * (26265247715766492172670174235129751920748294401215582384177013536753529868884677660307434204650545241 : Int) * (392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955 : Int) = (26978499961316243684660914377654504819508709791191915036094803799397617704638082051197831164568349662136995736180523415161 : Int) * 4977684616553135814279969 * 78785987116329654595042516351803343230354501840865813594180817963814580554498266251879122930838785195 := rfl
  have hBridge23 : ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH1) = N3.frac (26978499961316243684660914377654504819508709791191915036094803799397617704638082051197831164568349662136995736180523415161) (392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955 + (26978499961316243684660914377654504819508709791191915036094803799397617704638082051197831164568349662136995736180523415161 : Int) * 1) * (392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955 : Int) = (392198774568868991443463654638416979674105367635554189448284549297650513294073017587294063303657834187170120435167658105674116 : Int) * 1 * 392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH1)) = N3.frac (392198774568868991443463654638416979674105367635554189448284549297650513294073017587294063303657834187170120435167658105674116) (392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (392198774568868991443463654638416979674105367635554189448284549297650513294073017587294063303657834187170120435167658105674116 : Int) * 392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955 = (392198774568868991443463654638416979674105367635554189448284549297650513294073017587294063303657834187170120435167658105674116 : Int) * 392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P01LogY ^ 2) * q11EdgeS001G017082P01LogH1)) = q11EdgeS001G017082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P01LogY ^ 2) 0 5 q11EdgeS001G017082P01LogH1 q11EdgeS001G017082P01LogH0 q11EdgeS001G017082P01LogH1_exact hBridge32
theorem q11EdgeS001G017082P01LogP0_exact : (q11EdgeS001G017082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P01LogP0 := by
  have hBridge1 : q11EdgeS001G017082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082P01LogP1_exact : (q11EdgeS001G017082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P01LogP1 := by
  have hBridge1 : q11EdgeS001G017082P01LogP1 = N3.frac (1027155740287254201121) (4977684616553135814279969) := rfl
  have hBridge2 : q11EdgeS001G017082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt4 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge8 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge10 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1027155740287254201121 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 1 * 4977684616553135814279969 := rfl
  have hBridge15 : (q11EdgeS001G017082P01LogP0 * (q11EdgeS001G017082P01LogY ^ 2)) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1027155740287254201121 : Int) * 4977684616553135814279969 = (1027155740287254201121 : Int) * 4977684616553135814279969 := rfl
  have hBridge19 : (q11EdgeS001G017082P01LogP0 * (q11EdgeS001G017082P01LogY ^ 2)) = q11EdgeS001G017082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P01LogY ^ 2) 0 q11EdgeS001G017082P01LogP0 q11EdgeS001G017082P01LogP1 q11EdgeS001G017082P01LogP0_exact hBridge19
theorem q11EdgeS001G017082P01LogP2_exact : (q11EdgeS001G017082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P01LogP2 := by
  have hBridge1 : q11EdgeS001G017082P01LogP2 = N3.frac (1055048914805057203123614145141663917656641) (24777344141869738722906028845552972357497914640961) := rfl
  have hBridge2 : q11EdgeS001G017082P01LogP1 = N3.frac (1027155740287254201121) (4977684616553135814279969) := rfl
  have hBridge3 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt4 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge8 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge10 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge9.trans hBridge8
  have hInt11 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24777344141869738722906028845552972357497914640961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1027155740287254201121 : Int) * (1027155740287254201121 : Int) * (24777344141869738722906028845552972357497914640961 : Int) = (1055048914805057203123614145141663917656641 : Int) * 4977684616553135814279969 * 4977684616553135814279969 := rfl
  have hBridge15 : (q11EdgeS001G017082P01LogP1 * (q11EdgeS001G017082P01LogY ^ 2)) = N3.frac (1055048914805057203123614145141663917656641) (24777344141869738722906028845552972357497914640961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24777344141869738722906028845552972357497914640961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24777344141869738722906028845552972357497914640961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1055048914805057203123614145141663917656641 : Int) * 24777344141869738722906028845552972357497914640961 = (1055048914805057203123614145141663917656641 : Int) * 24777344141869738722906028845552972357497914640961 := rfl
  have hBridge19 : (q11EdgeS001G017082P01LogP1 * (q11EdgeS001G017082P01LogY ^ 2)) = q11EdgeS001G017082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P01LogY ^ 2) 1 q11EdgeS001G017082P01LogP1 q11EdgeS001G017082P01LogP2 q11EdgeS001G017082P01LogP1_exact hBridge19
theorem q11EdgeS001G017082P01LogP3_exact : (q11EdgeS001G017082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P01LogP3 := by
  have hBridge1 : q11EdgeS001G017082P01LogP3 = N3.frac (1083699549125852720382670895061433613244830164308469536835294561) (123333804774027956344556964270678346108496323595337461292162814141369210209) := rfl
  have hBridge2 : q11EdgeS001G017082P01LogP2 = N3.frac (1055048914805057203123614145141663917656641) (24777344141869738722906028845552972357497914640961) := rfl
  have hBridge3 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt4 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge8 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge10 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge9.trans hBridge8
  have hInt11 : (24777344141869738722906028845552972357497914640961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123333804774027956344556964270678346108496323595337461292162814141369210209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1055048914805057203123614145141663917656641 : Int) * (1027155740287254201121 : Int) * (123333804774027956344556964270678346108496323595337461292162814141369210209 : Int) = (1083699549125852720382670895061433613244830164308469536835294561 : Int) * 24777344141869738722906028845552972357497914640961 * 4977684616553135814279969 := rfl
  have hBridge15 : (q11EdgeS001G017082P01LogP2 * (q11EdgeS001G017082P01LogY ^ 2)) = N3.frac (1083699549125852720382670895061433613244830164308469536835294561) (123333804774027956344556964270678346108496323595337461292162814141369210209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123333804774027956344556964270678346108496323595337461292162814141369210209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123333804774027956344556964270678346108496323595337461292162814141369210209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1083699549125852720382670895061433613244830164308469536835294561 : Int) * 123333804774027956344556964270678346108496323595337461292162814141369210209 = (1083699549125852720382670895061433613244830164308469536835294561 : Int) * 123333804774027956344556964270678346108496323595337461292162814141369210209 := rfl
  have hBridge19 : (q11EdgeS001G017082P01LogP2 * (q11EdgeS001G017082P01LogY ^ 2)) = q11EdgeS001G017082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P01LogY ^ 2) 2 q11EdgeS001G017082P01LogP2 q11EdgeS001G017082P01LogP3 q11EdgeS001G017082P01LogP2_exact hBridge19
theorem q11EdgeS001G017082P01LogP4_exact : (q11EdgeS001G017082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P01LogP4 := by
  have hBridge1 : q11EdgeS001G017082P01LogP4 = N3.frac (1113128212631328852375010123474717909846497465384207788807266827139717561676771402881) (613916782724646659182149478066000077119645468889863482552058321795957770554531944819837321539003521) := rfl
  have hBridge2 : q11EdgeS001G017082P01LogP3 = N3.frac (1083699549125852720382670895061433613244830164308469536835294561) (123333804774027956344556964270678346108496323595337461292162814141369210209) := rfl
  have hBridge3 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt4 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge8 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge10 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge9.trans hBridge8
  have hInt11 : (123333804774027956344556964270678346108496323595337461292162814141369210209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (613916782724646659182149478066000077119645468889863482552058321795957770554531944819837321539003521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1083699549125852720382670895061433613244830164308469536835294561 : Int) * (1027155740287254201121 : Int) * (613916782724646659182149478066000077119645468889863482552058321795957770554531944819837321539003521 : Int) = (1113128212631328852375010123474717909846497465384207788807266827139717561676771402881 : Int) * 123333804774027956344556964270678346108496323595337461292162814141369210209 * 4977684616553135814279969 := rfl
  have hBridge15 : (q11EdgeS001G017082P01LogP3 * (q11EdgeS001G017082P01LogY ^ 2)) = N3.frac (1113128212631328852375010123474717909846497465384207788807266827139717561676771402881) (613916782724646659182149478066000077119645468889863482552058321795957770554531944819837321539003521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (613916782724646659182149478066000077119645468889863482552058321795957770554531944819837321539003521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (613916782724646659182149478066000077119645468889863482552058321795957770554531944819837321539003521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1113128212631328852375010123474717909846497465384207788807266827139717561676771402881 : Int) * 613916782724646659182149478066000077119645468889863482552058321795957770554531944819837321539003521 = (1113128212631328852375010123474717909846497465384207788807266827139717561676771402881 : Int) * 613916782724646659182149478066000077119645468889863482552058321795957770554531944819837321539003521 := rfl
  have hBridge19 : (q11EdgeS001G017082P01LogP3 * (q11EdgeS001G017082P01LogY ^ 2)) = q11EdgeS001G017082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P01LogY ^ 2) 3 q11EdgeS001G017082P01LogP3 q11EdgeS001G017082P01LogP4 q11EdgeS001G017082P01LogP3_exact hBridge19
theorem q11EdgeS001G017082P01LogP5_exact : (q11EdgeS001G017082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P01LogP5 := by
  have hBridge1 : q11EdgeS001G017082P01LogP5 = N3.frac (1143356033279960690009263271670786522502650052298626864784983834911445993324603740766106701497120092829601) (3055884125212267598959316834213293442877552147473477902856481463588450252023649710430463886798648824707854416411154370770849) := rfl
  have hBridge2 : q11EdgeS001G017082P01LogP4 = N3.frac (1113128212631328852375010123474717909846497465384207788807266827139717561676771402881) (613916782724646659182149478066000077119645468889863482552058321795957770554531944819837321539003521) := rfl
  have hBridge3 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt4 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge8 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge10 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge9.trans hBridge8
  have hInt11 : (613916782724646659182149478066000077119645468889863482552058321795957770554531944819837321539003521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3055884125212267598959316834213293442877552147473477902856481463588450252023649710430463886798648824707854416411154370770849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1113128212631328852375010123474717909846497465384207788807266827139717561676771402881 : Int) * (1027155740287254201121 : Int) * (3055884125212267598959316834213293442877552147473477902856481463588450252023649710430463886798648824707854416411154370770849 : Int) = (1143356033279960690009263271670786522502650052298626864784983834911445993324603740766106701497120092829601 : Int) * 613916782724646659182149478066000077119645468889863482552058321795957770554531944819837321539003521 * 4977684616553135814279969 := rfl
  have hBridge15 : (q11EdgeS001G017082P01LogP4 * (q11EdgeS001G017082P01LogY ^ 2)) = N3.frac (1143356033279960690009263271670786522502650052298626864784983834911445993324603740766106701497120092829601) (3055884125212267598959316834213293442877552147473477902856481463588450252023649710430463886798648824707854416411154370770849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3055884125212267598959316834213293442877552147473477902856481463588450252023649710430463886798648824707854416411154370770849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3055884125212267598959316834213293442877552147473477902856481463588450252023649710430463886798648824707854416411154370770849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1143356033279960690009263271670786522502650052298626864784983834911445993324603740766106701497120092829601 : Int) * 3055884125212267598959316834213293442877552147473477902856481463588450252023649710430463886798648824707854416411154370770849 = (1143356033279960690009263271670786522502650052298626864784983834911445993324603740766106701497120092829601 : Int) * 3055884125212267598959316834213293442877552147473477902856481463588450252023649710430463886798648824707854416411154370770849 := rfl
  have hBridge19 : (q11EdgeS001G017082P01LogP4 * (q11EdgeS001G017082P01LogY ^ 2)) = q11EdgeS001G017082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P01LogY ^ 2) 4 q11EdgeS001G017082P01LogP4 q11EdgeS001G017082P01LogP5 q11EdgeS001G017082P01LogP4_exact hBridge19
theorem q11EdgeS001G017082P01LogP6_exact : (q11EdgeS001G017082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P01LogP6 := by
  have hBridge1 : q11EdgeS001G017082P01LogP6 = N3.frac (1174404712775576473654086020014722614096794739865067208660570941605583562677754784144773842282889657871257156007704395636182721) (15211227400038041115759567399321073850694780189121293086393825877576927909302179081813576285499827862536248638615514319806927253223189847116429823681) := rfl
  have hBridge2 : q11EdgeS001G017082P01LogP5 = N3.frac (1143356033279960690009263271670786522502650052298626864784983834911445993324603740766106701497120092829601) (3055884125212267598959316834213293442877552147473477902856481463588450252023649710430463886798648824707854416411154370770849) := rfl
  have hBridge3 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hInt4 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge8 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge10 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge9.trans hBridge8
  have hInt11 : (3055884125212267598959316834213293442877552147473477902856481463588450252023649710430463886798648824707854416411154370770849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15211227400038041115759567399321073850694780189121293086393825877576927909302179081813576285499827862536248638615514319806927253223189847116429823681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1143356033279960690009263271670786522502650052298626864784983834911445993324603740766106701497120092829601 : Int) * (1027155740287254201121 : Int) * (15211227400038041115759567399321073850694780189121293086393825877576927909302179081813576285499827862536248638615514319806927253223189847116429823681 : Int) = (1174404712775576473654086020014722614096794739865067208660570941605583562677754784144773842282889657871257156007704395636182721 : Int) * 3055884125212267598959316834213293442877552147473477902856481463588450252023649710430463886798648824707854416411154370770849 * 4977684616553135814279969 := rfl
  have hBridge15 : (q11EdgeS001G017082P01LogP5 * (q11EdgeS001G017082P01LogY ^ 2)) = N3.frac (1174404712775576473654086020014722614096794739865067208660570941605583562677754784144773842282889657871257156007704395636182721) (15211227400038041115759567399321073850694780189121293086393825877576927909302179081813576285499827862536248638615514319806927253223189847116429823681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15211227400038041115759567399321073850694780189121293086393825877576927909302179081813576285499827862536248638615514319806927253223189847116429823681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15211227400038041115759567399321073850694780189121293086393825877576927909302179081813576285499827862536248638615514319806927253223189847116429823681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1174404712775576473654086020014722614096794739865067208660570941605583562677754784144773842282889657871257156007704395636182721 : Int) * 15211227400038041115759567399321073850694780189121293086393825877576927909302179081813576285499827862536248638615514319806927253223189847116429823681 = (1174404712775576473654086020014722614096794739865067208660570941605583562677754784144773842282889657871257156007704395636182721 : Int) * 15211227400038041115759567399321073850694780189121293086393825877576927909302179081813576285499827862536248638615514319806927253223189847116429823681 := rfl
  have hBridge19 : (q11EdgeS001G017082P01LogP5 * (q11EdgeS001G017082P01LogY ^ 2)) = q11EdgeS001G017082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P01LogY ^ 2) 5 q11EdgeS001G017082P01LogP5 q11EdgeS001G017082P01LogP6 q11EdgeS001G017082P01LogP5_exact hBridge19
def q11EdgeS001G017082P01LogPositive : QI := ⟨((1555837826631 : Rat) / 1099511627776), ((1555837826633 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082P01LogPositive_exact : logPos q11EdgeS001G017082P01LogArgument q11EdgeS001G017082P01LogK = q11EdgeS001G017082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082P01LogArgument q11EdgeS001G017082P01LogK q11EdgeS001G017082P01LogDown q11EdgeS001G017082P01LogUp q11EdgeS001G017082P01LogY q11EdgeS001G017082P01LogH0 q11EdgeS001G017082P01LogP6 q11EdgeS001G017082P01LogPositive
    q11EdgeS001G017082P01LogDown_exact q11EdgeS001G017082P01LogUp_exact q11EdgeS001G017082P01LogY_exact q11EdgeS001G017082P01LogH0_exact q11EdgeS001G017082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P01LogDown = N3.frac (1131560898287) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082P01LogUp = N3.frac (70722556143) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G017082P01LogY = N3.frac (32049270511) (2231072526063) := rfl
  have hBridge7 : q11EdgeS001G017082P01LogH0 = N3.frac (392198774568868991443463654638416979674105367635554189448284549297650513294073017587294063303657834187170120435167658105674116) (392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955) := rfl
  have hBridge8 : q11EdgeS001G017082P01LogP6 = N3.frac (1174404712775576473654086020014722614096794739865067208660570941605583562677754784144773842282889657871257156007704395636182721) (15211227400038041115759567399321073850694780189121293086393825877576927909302179081813576285499827862536248638615514319806927253223189847116429823681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1131560898287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131560898286 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2231072526063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2231072526062 rfl
  have hInt15 : (0 : Int) * 2231072526063 ≤ (32049270511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32049270511 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G017082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32049270511 : Int) * (392198774568868991443463654638416979674105367635554189448284549297650513294073017587294063303657834187170120435167658105674116 : Int) * (874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165 : Int) = (12569684620240389706091311030303305674390991549268980679027413365342116357299747833641247991323288263648998995403137312267111567694793276 : Int) * 2231072526063 * 392171796068907675199778993724039325169285858925762997533248454493851115676368379505242865472493265837507983439431477582258955 := rfl
  have hBridge21 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogH0) = N3.frac (12569684620240389706091311030303305674390991549268980679027413365342116357299747833641247991323288263648998995403137312267111567694793276) (874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (12569684620240389706091311030303305674390991549268980679027413365342116357299747833641247991323288263648998995403137312267111567694793276 : Int) * (874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165 : Int) = (25139369240480779412182622060606611348781983098537961358054826730684232714599495667282495982646576527297997990806274624534223135389586552 : Int) * 1 * 874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogH0)) = N3.frac (25139369240480779412182622060606611348781983098537961358054826730684232714599495667282495982646576527297997990806274624534223135389586552) (874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15211227400038041115759567399321073850694780189121293086393825877576927909302179081813576285499827862536248638615514319806927253223189847116429823681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33937351539921592214431953036563371667259377744151372238561650795932534340214058039652213586538053427820418172059760340513590421294740230936667863190038367097903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32049270511 : Int) * (1174404712775576473654086020014722614096794739865067208660570941605583562677754784144773842282889657871257156007704395636182721 : Int) * (33937351539921592214431953036563371667259377744151372238561650795932534340214058039652213586538053427820418172059760340513590421294740230936667863190038367097903 : Int) = (37638814329137708038107267495915205261817236555977414609558320087223332268274486599180270658241180431880161004535446975867787964753040431 : Int) * 2231072526063 * 15211227400038041115759567399321073850694780189121293086393825877576927909302179081813576285499827862536248638615514319806927253223189847116429823681 := rfl
  have hBridge31 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogP6) = N3.frac (37638814329137708038107267495915205261817236555977414609558320087223332268274486599180270658241180431880161004535446975867787964753040431) (33937351539921592214431953036563371667259377744151372238561650795932534340214058039652213586538053427820418172059760340513590421294740230936667863190038367097903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2231072526063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (32049270511 : Int) * (32049270511 : Int) * (4977684616553135814279969 : Int) = (1027155740287254201121 : Int) * 2231072526063 * 2231072526063 := rfl
  have hBridge36 : (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) = N3.frac (1027155740287254201121) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G017082P01LogY ^ 2) = (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogY) := pow_two q11EdgeS001G017082P01LogY
  have hBridge38 : (q11EdgeS001G017082P01LogY ^ 2) = N3.frac (1027155740287254201121) (4977684616553135814279969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4977684616553135814279969 - (1027155740287254201121 : Int) * 1) * (4977684616553135814279969 : Int) = (4976657460812848560078848 : Int) * 1 * 4977684616553135814279969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G017082P01LogY ^ 2)) = N3.frac (4976657460812848560078848) (4977684616553135814279969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33937351539921592214431953036563371667259377744151372238561650795932534340214058039652213586538053427820418172059760340513590421294740230936667863190038367097903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4977684616553135814279969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33930348495709338467491274582149656191074519062364884542324655520581146890367562704129502952544804616162475409475803630425250455029673198475275556766881704574976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4976657460812848560078848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (37638814329137708038107267495915205261817236555977414609558320087223332268274486599180270658241180431880161004535446975867787964753040431 : Int) * 4977684616553135814279969 * (33930348495709338467491274582149656191074519062364884542324655520581146890367562704129502952544804616162475409475803630425250455029673198475275556766881704574976 : Int) = (37638814329137708038107267495915205261817236555977414609558320087223332268274486599180270658241180431880161004535446975867787964753040431 : Int) * 33937351539921592214431953036563371667259377744151372238561650795932534340214058039652213586538053427820418172059760340513590421294740230936667863190038367097903 * (4976657460812848560078848 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogP6) / ((1 : Rat) - (q11EdgeS001G017082P01LogY ^ 2))) = N3.frac (37638814329137708038107267495915205261817236555977414609558320087223332268274486599180270658241180431880161004535446975867787964753040431) (33930348495709338467491274582149656191074519062364884542324655520581146890367562704129502952544804616162475409475803630425250455029673198475275556766881704574976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33930348495709338467491274582149656191074519062364884542324655520581146890367562704129502952544804616162475409475803630425250455029673198475275556766881704574976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16965174247854669233745637291074828095537259531182442271162327760290573445183781352064751476272402308081237704737901815212625227514836599237637778383440852287488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (37638814329137708038107267495915205261817236555977414609558320087223332268274486599180270658241180431880161004535446975867787964753040431 : Int) * (16965174247854669233745637291074828095537259531182442271162327760290573445183781352064751476272402308081237704737901815212625227514836599237637778383440852287488 : Int) = (37638814329137708038107267495915205261817236555977414609558320087223332268274486599180270658241180431880161004535446975867787964753040431 : Int) * 1 * 33930348495709338467491274582149656191074519062364884542324655520581146890367562704129502952544804616162475409475803630425250455029673198475275556766881704574976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogP6) / ((1 : Rat) - (q11EdgeS001G017082P01LogY ^ 2)))) = N3.frac (37638814329137708038107267495915205261817236555977414609558320087223332268274486599180270658241180431880161004535446975867787964753040431) (16965174247854669233745637291074828095537259531182442271162327760290573445183781352064751476272402308081237704737901815212625227514836599237637778383440852287488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G017082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G017082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G017082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G017082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((70722556143 : Int) * 1099511627776 - (1131560898287 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G017082P01LogUp - q11EdgeS001G017082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1131560898287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1131560898287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1131560898287 : Int) = (1 : Int) * 1099511627776 * (1131560898287 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G017082P01LogUp - q11EdgeS001G017082P01LogDown) / q11EdgeS001G017082P01LogDown) = N3.frac (1) (1131560898287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16965174247854669233745637291074828095537259531182442271162327760290573445183781352064751476272402308081237704737901815212625227514836599237637778383440852287488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((25139369240480779412182622060606611348781983098537961358054826730684232714599495667282495982646576527297997990806274624534223135389586552 : Int) * 16965174247854669233745637291074828095537259531182442271162327760290573445183781352064751476272402308081237704737901815212625227514836599237637778383440852287488 - (37638814329137708038107267495915205261817236555977414609558320087223332268274486599180270658241180431880161004535446975867787964753040431 : Int) * 874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165) * (6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880 : Int) = (187665044236151557404988026855016557664880244071771067585436649869202642389975906616237208472700223260327946055388707618630386195719433365277085121985214940112209 : Int) * 874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165 * 16965174247854669233745637291074828095537259531182442271162327760290573445183781352064751476272402308081237704737901815212625227514836599237637778383440852287488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogP6) / ((1 : Rat) - (q11EdgeS001G017082P01LogY ^ 2))))) = N3.frac (187665044236151557404988026855016557664880244071771067585436649869202642389975906616237208472700223260327946055388707618630386195719433365277085121985214940112209) (6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G017082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (622901161711125150202948604303723222425636760664485957565068835040270879401755888037198001705634583340766574509057254682241507777520379133843473880541298688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((187665044236151557404988026855016557664880244071771067585436649869202642389975906616237208472700223260327946055388707618630386195719433365277085121985214940112209 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880) * (622901161711125150202948604303723222425636760664485957565068835040270879401755888037198001705634583340766574509057254682241507777520379133843473880541298688000000000000000000000 : Int) = (881421501292687962761737282488816936685836926024191406412933393575338590327552425273945605762652306451053462319545262503697791562113939266972336556530669220314608603672815180417 : Int) * 6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogP6) / ((1 : Rat) - (q11EdgeS001G017082P01LogY ^ 2))))) + ((q11EdgeS001G017082P01LogK : Rat) * L2.lo)) = N3.frac (881421501292687962761737282488816936685836926024191406412933393575338590327552425273945605762652306451053462319545262503697791562113939266972336556530669220314608603672815180417) (622901161711125150202948604303723222425636760664485957565068835040270879401755888037198001705634583340766574509057254682241507777520379133843473880541298688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16965174247854669233745637291074828095537259531182442271162327760290573445183781352064751476272402308081237704737901815212625227514836599237637778383440852287488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((25139369240480779412182622060606611348781983098537961358054826730684232714599495667282495982646576527297997990806274624534223135389586552 : Int) * 16965174247854669233745637291074828095537259531182442271162327760290573445183781352064751476272402308081237704737901815212625227514836599237637778383440852287488 + (37638814329137708038107267495915205261817236555977414609558320087223332268274486599180270658241180431880161004535446975867787964753040431 : Int) * 874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165) * (6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880 : Int) = (187665044236151557405017008742049993700069586667742922293488249141350744999225266522704370438546794615009314863795553327562933919692925659448503318718074781244079 : Int) * 874963719706121540121099657707216640733388456375246706496159467197787112753106019256900038022024034654845517905141557650047042605652644165 * 16965174247854669233745637291074828095537259531182442271162327760290573445183781352064751476272402308081237704737901815212625227514836599237637778383440852287488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogP6) / ((1 : Rat) - (q11EdgeS001G017082P01LogY ^ 2))))) = N3.frac (187665044236151557405017008742049993700069586667742922293488249141350744999225266522704370438546794615009314863795553327562933919692925659448503318718074781244079) (6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1131560898287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((187665044236151557405017008742049993700069586667742922293488249141350744999225266522704370438546794615009314863795553327562933919692925659448503318718074781244079 : Int) * 1131560898287 + (1 : Int) * 6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880) * (6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880 : Int) = (187665044241923754107211137759631471960922255823793177462095901966949796254851937236834067526745141191361186489884818705869133605361969874518399098186260731206319 : Int) * 6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880 * 1131560898287 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogP6) / ((1 : Rat) - (q11EdgeS001G017082P01LogY ^ 2))))) + ((q11EdgeS001G017082P01LogUp - q11EdgeS001G017082P01LogDown) / q11EdgeS001G017082P01LogDown)) = N3.frac (187665044241923754107211137759631471960922255823793177462095901966949796254851937236834067526745141191361186489884818705869133605361969874518399098186260731206319) (6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G017082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (622901161711125150202948604303723222425636760664485957565068835040270879401755888037198001705634583340766574509057254682241507777520379133843473880541298688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((187665044241923754107211137759631471960922255823793177462095901966949796254851937236834067526745141191361186489884818705869133605361969874518399098186260731206319 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880) * (622901161711125150202948604303723222425636760664485957565068835040270879401755888037198001705634583340766574509057254682241507777520379133843473880541298688000000000000000000000 : Int) = (881421501293238442337398588400402077830210452832562924310560550971345902569456781562476012772429035040313859188367919217608972100509889670849121396293115621196098461284971996543 : Int) * 6531592085424047654992070357063808816781844919505240274397496187711870776395755820544929318364874888611276516324092198856860712593212090706490544677624728130682880 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogP6) / ((1 : Rat) - (q11EdgeS001G017082P01LogY ^ 2))))) + ((q11EdgeS001G017082P01LogUp - q11EdgeS001G017082P01LogDown) / q11EdgeS001G017082P01LogDown)) + ((q11EdgeS001G017082P01LogK : Rat) * L2.hi)) = N3.frac (881421501293238442337398588400402077830210452832562924310560550971345902569456781562476012772429035040313859188367919217608972100509889670849121396293115621196098461284971996543) (622901161711125150202948604303723222425636760664485957565068835040270879401755888037198001705634583340766574509057254682241507777520379133843473880541298688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (622901161711125150202948604303723222425636760664485957565068835040270879401755888037198001705634583340766574509057254682241507777520379133843473880541298688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1555837826631 : Int) * 622901161711125150202948604303723222425636760664485957565068835040270879401755888037198001705634583340766574509057254682241507777520379133843473880541298688000000000000000000000 ≤ (881421501292687962761737282488816936685836926024191406412933393575338590327552425273945605762652306451053462319545262503697791562113939266972336556530669220314608603672815180417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 527003397200046831246299171855991529253845614419571716122091571449389805931024257465462201549071479301527285987900047602465425098205342388756885118604312528631471140698788462592 rfl
  have hInt114 : (881421501292687962761737282488816936685836926024191406412933393575338590327552425273945605762652306451053462319545262503697791562113939266972336556530669220314608603672815180417 : Int) * 1099511627776 < ((1555837826631 : Int)+1) * 622901161711125150202948604303723222425636760664485957565068835040270879401755888037198001705634583340766574509057254682241507777520379133843473880541298688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95897764511078318956649432447731693171791146244914241442977263590881073470731630571735800156563104039239288521157207079776082679315036745086588761936986159368528859301211537407 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogP6) / ((1 : Rat) - (q11EdgeS001G017082P01LogY ^ 2))))) + ((q11EdgeS001G017082P01LogK : Rat) * L2.lo))) = N3.frac (1555837826631) 1099511627776 := root129_rdn_cert (1555837826631 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (622901161711125150202948604303723222425636760664485957565068835040270879401755888037198001705634583340766574509057254682241507777520379133843473880541298688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1555837826633 : Int)-1) * 622901161711125150202948604303723222425636760664485957565068835040270879401755888037198001705634583340766574509057254682241507777520379133843473880541298688000000000000000000000 < (881421501293238442337398588400402077830210452832562924310560550971345902569456781562476012772429035040313859188367919217608972100509889670849121396293115621196098461284971996543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509360929781725895548220643617116191662750521131038914984780062704069587436798099619675797345291969131733539660180050177767413893813283359440182627222568451808476525570574778367 rfl
  have hInt118 : (881421501293238442337398588400402077830210452832562924310560550971345902569456781562476012772429035040313859188367919217608972100509889670849121396293115621196098461284971996543 : Int) * 1099511627776 ≤ (1555837826633 : Int) * 622901161711125150202948604303723222425636760664485957565068835040270879401755888037198001705634583340766574509057254682241507777520379133843473880541298688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113540231929399254654727960686607030762886239533447042580288772336201291964957788417522204360342614209033034848877204504474093883707095774403291253318730236191523474429425221632 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogP6) / ((1 : Rat) - (q11EdgeS001G017082P01LogY ^ 2))))) + ((q11EdgeS001G017082P01LogUp - q11EdgeS001G017082P01LogDown) / q11EdgeS001G017082P01LogDown)) + ((q11EdgeS001G017082P01LogK : Rat) * L2.hi))) = N3.frac (1555837826633) 1099511627776 := root129_rup_cert (1555837826633 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G017082P01LogPositive.lo = N3.frac (1555837826631) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G017082P01LogPositive.hi = N3.frac (1555837826633) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1555837826631 : Int) * 1099511627776 = (1555837826631 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogP6) / ((1 : Rat) - (q11EdgeS001G017082P01LogY ^ 2))))) + ((q11EdgeS001G017082P01LogK : Rat) * L2.lo))) = q11EdgeS001G017082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1555837826633 : Int) * 1099511627776 = (1555837826633 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P01LogY * q11EdgeS001G017082P01LogP6) / ((1 : Rat) - (q11EdgeS001G017082P01LogY ^ 2))))) + ((q11EdgeS001G017082P01LogUp - q11EdgeS001G017082P01LogDown) / q11EdgeS001G017082P01LogDown)) + ((q11EdgeS001G017082P01LogK : Rat) * L2.hi))) = q11EdgeS001G017082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G017082P01LogValue : QI := ⟨((1555837826631 : Rat) / 1099511627776), ((1555837826633 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082P01LogValue_exact : logI q11EdgeS001G017082P01LogArgument = q11EdgeS001G017082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082P01LogArgument q11EdgeS001G017082P01LogK q11EdgeS001G017082P01LogPositive q11EdgeS001G017082P01LogValue q11EdgeS001G017082P01LogK_exact q11EdgeS001G017082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P01LogArgument = N3.frac (1614314206883241257569619673074386585718849) (392147971010331530427364025521872006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (392147971010331530427364025521872006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392147971010331530427364025521872006249999 rfl
  have hInt7 : (0 : Int) * 392147971010331530427364025521872006250000 < (1614314206883241257569619673074386585718849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1614314206883241257569619673074386585718848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P01LogPositive.lo = N3.frac (1555837826631) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G017082P01LogPositive.hi = N3.frac (1555837826633) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G017082P01LogValue.lo = N3.frac (1555837826631) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G017082P01LogValue.hi = N3.frac (1555837826633) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1555837826631 : Int) * 1099511627776 = (1555837826631 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G017082P01LogPositive.lo = q11EdgeS001G017082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1555837826633 : Int) * 1099511627776 = (1555837826633 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G017082P01LogPositive.hi = q11EdgeS001G017082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082P01AtanMagnitude : Rat := ((181283675855796490601 : Rat) / 9023123837500000000)
def q11EdgeS001G017082P01AtanReduced : Rat := ((9023123837500000000 : Rat) / 181283675855796490601)
def q11EdgeS001G017082P01AtanRatio : Rat := ((9023123837500000000 : Rat) / 181283675855796490601)
def q11EdgeS001G017082P01AtanDown : Rat := ((6840818355 : Rat) / 137438953472)
def q11EdgeS001G017082P01AtanUp : Rat := ((54726546841 : Rat) / 1099511627776)
def q11EdgeS001G017082P01AtanIndex : Nat := 0
theorem q11EdgeS001G017082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082P01AtanArgument = q11EdgeS001G017082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082P01AtanArgument = N3.frac (181283675855796490601) (9023123837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9023123837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9023123837499999999 rfl
  have hInt5 : (0 : Int) * 9023123837500000000 ≤ (181283675855796490601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181283675855796490601 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082P01AtanMagnitude = N3.frac (181283675855796490601) (9023123837500000000) := rfl
  have hInt8 : (9023123837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9023123837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (181283675855796490601 : Int) * 9023123837500000000 = (181283675855796490601 : Int) * 9023123837500000000 := rfl
  have hBridge11 : q11EdgeS001G017082P01AtanArgument = q11EdgeS001G017082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082P01AtanMagnitude = q11EdgeS001G017082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G017082P01AtanMagnitude = N3.frac (181283675855796490601) (9023123837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9023123837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9023123837499999999 rfl
  have hInt5 : (1 : Int) * 9023123837500000000 < (181283675855796490601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172260552018296490600 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9023123837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (181283675855796490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (181283675855796490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9023123837500000000 * (181283675855796490601 : Int) = (9023123837500000000 : Int) * 1 * (181283675855796490601 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082P01AtanMagnitude) = N3.frac (9023123837500000000) (181283675855796490601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082P01AtanReduced = N3.frac (9023123837500000000) (181283675855796490601) := rfl
  have hInt14 : (181283675855796490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (181283675855796490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9023123837500000000 : Int) * 181283675855796490601 = (9023123837500000000 : Int) * 181283675855796490601 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082P01AtanMagnitude) = q11EdgeS001G017082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082P01AtanIndex_exact : atIdx q11EdgeS001G017082P01AtanReduced = q11EdgeS001G017082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G017082P01AtanReduced = N3.frac (9023123837500000000) (181283675855796490601) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (181283675855796490601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181283675855796490600 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9023123837500000000 : Int) * 8 < (1 : Int) * 181283675855796490601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109098685155796490600 rfl
  have hBridge13 : q11EdgeS001G017082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082P01AtanIndex]
theorem q11EdgeS001G017082P01AtanRatio_exact : (q11EdgeS001G017082P01AtanReduced - (q11EdgeS001G017082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082P01AtanReduced * ((q11EdgeS001G017082P01AtanIndex : Rat) / 4)) = q11EdgeS001G017082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G017082P01AtanReduced = N3.frac (9023123837500000000) (181283675855796490601) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (181283675855796490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (181283675855796490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9023123837500000000 : Int) * 1 - (0 : Int) * 181283675855796490601) * (181283675855796490601 : Int) = (9023123837500000000 : Int) * 181283675855796490601 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082P01AtanReduced - ((q11EdgeS001G017082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (9023123837500000000) (181283675855796490601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (181283675855796490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9023123837500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 181283675855796490601 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082P01AtanReduced * ((q11EdgeS001G017082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082P01AtanReduced * ((q11EdgeS001G017082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (181283675855796490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181283675855796490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9023123837500000000 : Int) * 1 * (181283675855796490601 : Int) = (9023123837500000000 : Int) * 181283675855796490601 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P01AtanReduced - ((q11EdgeS001G017082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P01AtanReduced * ((q11EdgeS001G017082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9023123837500000000) (181283675855796490601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082P01AtanRatio = N3.frac (9023123837500000000) (181283675855796490601) := rfl
  have hInt35 : (181283675855796490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (181283675855796490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9023123837500000000 : Int) * 181283675855796490601 = (9023123837500000000 : Int) * 181283675855796490601 := rfl
  have hBridge38 : ((q11EdgeS001G017082P01AtanReduced - ((q11EdgeS001G017082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P01AtanReduced * ((q11EdgeS001G017082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082P01AtanDown_exact : rdn q11EdgeS001G017082P01AtanRatio = q11EdgeS001G017082P01AtanDown := by
  have hBridge1 : q11EdgeS001G017082P01AtanRatio = N3.frac (9023123837500000000) (181283675855796490601) := rfl
  have hInt2 : 0 < (181283675855796490601 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54726546840 : Int) * 181283675855796490601 ≤ (9023123837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144428982016753749160 rfl
  have hInt4 : (9023123837500000000 : Int) * 1099511627776 < ((54726546840 : Int)+1) * 181283675855796490601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36854693839042741440 rfl
  have hBridge5 : (rdn q11EdgeS001G017082P01AtanRatio) = N3.frac (54726546840) 1099511627776 := root129_rdn_cert (54726546840 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54726546840 : Int) * 137438953472 = (6840818355 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082P01AtanRatio) = q11EdgeS001G017082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082P01AtanUp_exact : rup q11EdgeS001G017082P01AtanRatio = q11EdgeS001G017082P01AtanUp := by
  have hBridge1 : q11EdgeS001G017082P01AtanRatio = N3.frac (9023123837500000000) (181283675855796490601) := rfl
  have hInt2 : 0 < (181283675855796490601 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54726546841 : Int)-1) * 181283675855796490601 < (9023123837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144428982016753749159 rfl
  have hInt4 : (9023123837500000000 : Int) * 1099511627776 ≤ (54726546841 : Int) * 181283675855796490601 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36854693839042741441 rfl
  have hBridge5 : (rup q11EdgeS001G017082P01AtanRatio) = N3.frac (54726546841) 1099511627776 := root129_rup_cert (54726546841 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P01AtanUp = N3.frac (54726546841) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54726546841 : Int) * 1099511627776 = (54726546841 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082P01AtanRatio) = q11EdgeS001G017082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082P01AtanH0 : Rat := ((26432170352336882227061086285682068606919476550342075519977582260366330797104934306859051276647909590790408589239 : Rat) / (11 * 2 ^ 370))
def q11EdgeS001G017082P01AtanH1 : Rat := ((1398384205828983695670005996490654220400690055224470359671742557170778549016724559398119011 : Rat) / (33 * 2 ^ 296))
def q11EdgeS001G017082P01AtanH2 : Rat := ((74008909761032969781267185002400569639660107027338374929725317781219 : Rat) / (55 * 2 ^ 222))
def q11EdgeS001G017082P01AtanH3 : Rat := ((3917383660198923341510511185876969659415116791 : Rat) / (77 * 2 ^ 148))
def q11EdgeS001G017082P01AtanH4 : Rat := ((207362954084369445248399 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G017082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P01AtanP1 : Rat := ((46796795766104906025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G017082P01AtanP2 : Rat := ((2189940093974534058409106785574081300625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G017082P01AtanP3 : Rat := ((102482179317730855446629079938289854905102877366025398765625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G017082P01AtanP4 : Rat := ((4795837615197191062957930123093393679729605897292755708284193820977291625390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G017082P01AtanP5 : Rat := ((224429833405786560250878520726081225365583069913978817221407633788885637061315547375779269541015625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G017082P01AtanP6 : Rat := ((10502597077711541904362029136528963801327462903451998389632429251100701338054631771188535027153464947784795273681640625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G017082P01AtanH6_exact : hsum (-q11EdgeS001G017082P01AtanDown ^ 2) 6 0 = q11EdgeS001G017082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6840818355 : Int) * (6840818355 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01AtanDown ^ 2) = (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) := pow_two q11EdgeS001G017082P01AtanDown
  have hBridge8 : (q11EdgeS001G017082P01AtanDown ^ 2) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P01AtanDown ^ 2)) = N3.frac (-46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082P01AtanH5_exact : hsum (-q11EdgeS001G017082P01AtanDown ^ 2) 5 1 = q11EdgeS001G017082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6840818355 : Int) * (6840818355 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01AtanDown ^ 2) = (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) := pow_two q11EdgeS001G017082P01AtanDown
  have hBridge8 : (q11EdgeS001G017082P01AtanDown ^ 2) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P01AtanDown ^ 2)) = N3.frac (-46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-46796795766104906025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH6)) = q11EdgeS001G017082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P01AtanDown ^ 2) 5 0 q11EdgeS001G017082P01AtanH6 q11EdgeS001G017082P01AtanH5 q11EdgeS001G017082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7391d67f10aae298 : q11EdgeS001G017082P01AtanH4 = N3.frac (207362954084369445248399) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanH4_exact : hsum (-q11EdgeS001G017082P01AtanDown ^ 2) 4 2 = q11EdgeS001G017082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6840818355 : Int) * (6840818355 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01AtanDown ^ 2) = (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) := pow_two q11EdgeS001G017082P01AtanDown
  have hBridge8 : (q11EdgeS001G017082P01AtanDown ^ 2) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P01AtanDown ^ 2)) = N3.frac (-46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P01AtanH4 = N3.frac (207362954084369445248399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7391d67f10aae298
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46796795766104906025 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-46796795766104906025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH5) = N3.frac (-46796795766104906025) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-46796795766104906025 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207362954084369445248399 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH5)) = N3.frac (207362954084369445248399) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207362954084369445248399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207362954084369445248399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH5)) = q11EdgeS001G017082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P01AtanDown ^ 2) 4 1 q11EdgeS001G017082P01AtanH5 q11EdgeS001G017082P01AtanH4 q11EdgeS001G017082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b065931f3592847b : q11EdgeS001G017082P01AtanH3 = N3.frac (3917383660198923341510511185876969659415116791) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanH3_exact : hsum (-q11EdgeS001G017082P01AtanDown ^ 2) 3 3 = q11EdgeS001G017082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6840818355 : Int) * (6840818355 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01AtanDown ^ 2) = (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) := pow_two q11EdgeS001G017082P01AtanDown
  have hBridge8 : (q11EdgeS001G017082P01AtanDown ^ 2) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P01AtanDown ^ 2)) = N3.frac (-46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P01AtanH3 = N3.frac (3917383660198923341510511185876969659415116791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b065931f3592847b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P01AtanH4 = N3.frac (207362954084369445248399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7391d67f10aae298
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46796795766104906025 : Int) * (207362954084369445248399 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1078213534638047342825032872734566519633775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH4) = N3.frac (-1078213534638047342825032872734566519633775) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1078213534638047342825032872734566519633775 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3917383660198923341510511185876969659415116791 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH4)) = N3.frac (3917383660198923341510511185876969659415116791) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3917383660198923341510511185876969659415116791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3917383660198923341510511185876969659415116791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH4)) = q11EdgeS001G017082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P01AtanDown ^ 2) 3 2 q11EdgeS001G017082P01AtanH4 q11EdgeS001G017082P01AtanH3 q11EdgeS001G017082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_56472d860d0dbee9 : q11EdgeS001G017082P01AtanH2 = N3.frac (74008909761032969781267185002400569639660107027338374929725317781219) (((55 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanH2_exact : hsum (-q11EdgeS001G017082P01AtanDown ^ 2) 2 4 = q11EdgeS001G017082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6840818355 : Int) * (6840818355 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01AtanDown ^ 2) = (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) := pow_two q11EdgeS001G017082P01AtanDown
  have hBridge8 : (q11EdgeS001G017082P01AtanDown ^ 2) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P01AtanDown ^ 2)) = N3.frac (-46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P01AtanH2 = N3.frac (74008909761032969781267185002400569639660107027338374929725317781219) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_56472d860d0dbee9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P01AtanH3 = N3.frac (3917383660198923341510511185876969659415116791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b065931f3592847b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46796795766104906025 : Int) * (3917383660198923341510511185876969659415116791 : Int) * (((11 * 2 ^ 222 : Nat) : Int) : Int) = (-26188714726257930813421297380682942568408026929639878661922080825 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH3) = N3.frac (-26188714726257930813421297380682942568408026929639878661922080825) (((11 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 222 : Nat) : Int) + (-26188714726257930813421297380682942568408026929639878661922080825 : Int) * 5) * (((55 * 2 ^ 222 : Nat) : Int) : Int) = (74008909761032969781267185002400569639660107027338374929725317781219 : Int) * 5 * ((11 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH3)) = N3.frac (74008909761032969781267185002400569639660107027338374929725317781219) (((55 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (74008909761032969781267185002400569639660107027338374929725317781219 : Int) * ((55 * 2 ^ 222 : Nat) : Int) = (74008909761032969781267185002400569639660107027338374929725317781219 : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH3)) = q11EdgeS001G017082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P01AtanDown ^ 2) 2 3 q11EdgeS001G017082P01AtanH3 q11EdgeS001G017082P01AtanH2 q11EdgeS001G017082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a46992d21b50ef07 : q11EdgeS001G017082P01AtanH1 = N3.frac (1398384205828983695670005996490654220400690055224470359671742557170778549016724559398119011) (((33 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanH1_exact : hsum (-q11EdgeS001G017082P01AtanDown ^ 2) 1 5 = q11EdgeS001G017082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6840818355 : Int) * (6840818355 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01AtanDown ^ 2) = (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) := pow_two q11EdgeS001G017082P01AtanDown
  have hBridge8 : (q11EdgeS001G017082P01AtanDown ^ 2) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P01AtanDown ^ 2)) = N3.frac (-46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P01AtanH1 = N3.frac (1398384205828983695670005996490654220400690055224470359671742557170778549016724559398119011) (((33 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a46992d21b50ef07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P01AtanH2 = N3.frac (74008909761032969781267185002400569639660107027338374929725317781219) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_56472d860d0dbee9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46796795766104906025 : Int) * (74008909761032969781267185002400569639660107027338374929725317781219 : Int) * (((11 * 2 ^ 296 : Nat) : Int) : Int) = (-692675966991829546516804763597755107398155140286937546868000586786198190189808700988895 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH2) = N3.frac (-692675966991829546516804763597755107398155140286937546868000586786198190189808700988895) (((11 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 296 : Nat) : Int) + (-692675966991829546516804763597755107398155140286937546868000586786198190189808700988895 : Int) * 3) * (((33 * 2 ^ 296 : Nat) : Int) : Int) = (1398384205828983695670005996490654220400690055224470359671742557170778549016724559398119011 : Int) * 3 * ((11 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH2)) = N3.frac (1398384205828983695670005996490654220400690055224470359671742557170778549016724559398119011) (((33 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (1398384205828983695670005996490654220400690055224470359671742557170778549016724559398119011 : Int) * ((33 * 2 ^ 296 : Nat) : Int) = (1398384205828983695670005996490654220400690055224470359671742557170778549016724559398119011 : Int) * ((33 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH2)) = q11EdgeS001G017082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P01AtanDown ^ 2) 1 4 q11EdgeS001G017082P01AtanH2 q11EdgeS001G017082P01AtanH1 q11EdgeS001G017082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f058e0761aac0af2 : q11EdgeS001G017082P01AtanH0 = N3.frac (26432170352336882227061086285682068606919476550342075519977582260366330797104934306859051276647909590790408589239) (((11 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanH0_exact : hsum (-q11EdgeS001G017082P01AtanDown ^ 2) 0 6 = q11EdgeS001G017082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6840818355 : Int) * (6840818355 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P01AtanDown ^ 2) = (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) := pow_two q11EdgeS001G017082P01AtanDown
  have hBridge8 : (q11EdgeS001G017082P01AtanDown ^ 2) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P01AtanDown ^ 2)) = N3.frac (-46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P01AtanH0 = N3.frac (26432170352336882227061086285682068606919476550342075519977582260366330797104934306859051276647909590790408589239) (((11 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f058e0761aac0af2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P01AtanH1 = N3.frac (1398384205828983695670005996490654220400690055224470359671742557170778549016724559398119011) (((33 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a46992d21b50ef07
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46796795766104906025 : Int) * (1398384205828983695670005996490654220400690055224470359671742557170778549016724559398119011 : Int) * (((11 * 2 ^ 370 : Nat) : Int) : Int) = (-21813300027575251886023156553023669440211680561239503669343242972471661786015200316054241158125080161306980425 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((33 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH1) = N3.frac (-21813300027575251886023156553023669440211680561239503669343242972471661786015200316054241158125080161306980425) (((11 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 370 : Nat) : Int) + (-21813300027575251886023156553023669440211680561239503669343242972471661786015200316054241158125080161306980425 : Int) * 1) * (((11 * 2 ^ 370 : Nat) : Int) : Int) = (26432170352336882227061086285682068606919476550342075519977582260366330797104934306859051276647909590790408589239 : Int) * 1 * ((11 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH1)) = N3.frac (26432170352336882227061086285682068606919476550342075519977582260366330797104934306859051276647909590790408589239) (((11 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (26432170352336882227061086285682068606919476550342075519977582260366330797104934306859051276647909590790408589239 : Int) * ((11 * 2 ^ 370 : Nat) : Int) = (26432170352336882227061086285682068606919476550342075519977582260366330797104934306859051276647909590790408589239 : Int) * ((11 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P01AtanDown ^ 2)) * q11EdgeS001G017082P01AtanH1)) = q11EdgeS001G017082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P01AtanDown ^ 2) 0 5 q11EdgeS001G017082P01AtanH1 q11EdgeS001G017082P01AtanH0 q11EdgeS001G017082P01AtanH1_exact hBridge33
theorem q11EdgeS001G017082P01AtanP0_exact : (q11EdgeS001G017082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G017082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a770265684ae3520 : q11EdgeS001G017082P01AtanP1 = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanP1_exact : (q11EdgeS001G017082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G017082P01AtanP1 = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a770265684ae3520
  have hBridge2 : q11EdgeS001G017082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6840818355 : Int) * (6840818355 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P01AtanDown ^ 2) = (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) := pow_two q11EdgeS001G017082P01AtanDown
  have hBridge10 : (q11EdgeS001G017082P01AtanDown ^ 2) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (46796795766104906025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P01AtanP0 * (q11EdgeS001G017082P01AtanDown ^ 2)) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46796795766104906025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (46796795766104906025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P01AtanP0 * (q11EdgeS001G017082P01AtanDown ^ 2)) = q11EdgeS001G017082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P01AtanDown ^ 2) 0 q11EdgeS001G017082P01AtanP0 q11EdgeS001G017082P01AtanP1 q11EdgeS001G017082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0cbd8eac0a31d987 : q11EdgeS001G017082P01AtanP2 = N3.frac (2189940093974534058409106785574081300625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanP2_exact : (q11EdgeS001G017082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G017082P01AtanP2 = N3.frac (2189940093974534058409106785574081300625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0cbd8eac0a31d987
  have hBridge2 : q11EdgeS001G017082P01AtanP1 = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a770265684ae3520
  have hBridge3 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6840818355 : Int) * (6840818355 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P01AtanDown ^ 2) = (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) := pow_two q11EdgeS001G017082P01AtanDown
  have hBridge10 : (q11EdgeS001G017082P01AtanDown ^ 2) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46796795766104906025 : Int) * (46796795766104906025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2189940093974534058409106785574081300625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P01AtanP1 * (q11EdgeS001G017082P01AtanDown ^ 2)) = N3.frac (2189940093974534058409106785574081300625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2189940093974534058409106785574081300625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2189940093974534058409106785574081300625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P01AtanP1 * (q11EdgeS001G017082P01AtanDown ^ 2)) = q11EdgeS001G017082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P01AtanDown ^ 2) 1 q11EdgeS001G017082P01AtanP1 q11EdgeS001G017082P01AtanP2 q11EdgeS001G017082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e8947bd9223d8ba3 : q11EdgeS001G017082P01AtanP3 = N3.frac (102482179317730855446629079938289854905102877366025398765625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanP3_exact : (q11EdgeS001G017082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G017082P01AtanP3 = N3.frac (102482179317730855446629079938289854905102877366025398765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e8947bd9223d8ba3
  have hBridge2 : q11EdgeS001G017082P01AtanP2 = N3.frac (2189940093974534058409106785574081300625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0cbd8eac0a31d987
  have hBridge3 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6840818355 : Int) * (6840818355 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P01AtanDown ^ 2) = (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) := pow_two q11EdgeS001G017082P01AtanDown
  have hBridge10 : (q11EdgeS001G017082P01AtanDown ^ 2) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2189940093974534058409106785574081300625 : Int) * (46796795766104906025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (102482179317730855446629079938289854905102877366025398765625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P01AtanP2 * (q11EdgeS001G017082P01AtanDown ^ 2)) = N3.frac (102482179317730855446629079938289854905102877366025398765625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102482179317730855446629079938289854905102877366025398765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (102482179317730855446629079938289854905102877366025398765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P01AtanP2 * (q11EdgeS001G017082P01AtanDown ^ 2)) = q11EdgeS001G017082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P01AtanDown ^ 2) 2 q11EdgeS001G017082P01AtanP2 q11EdgeS001G017082P01AtanP3 q11EdgeS001G017082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c0b50d04d87270e : q11EdgeS001G017082P01AtanP4 = N3.frac (4795837615197191062957930123093393679729605897292755708284193820977291625390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanP4_exact : (q11EdgeS001G017082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G017082P01AtanP4 = N3.frac (4795837615197191062957930123093393679729605897292755708284193820977291625390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7c0b50d04d87270e
  have hBridge2 : q11EdgeS001G017082P01AtanP3 = N3.frac (102482179317730855446629079938289854905102877366025398765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e8947bd9223d8ba3
  have hBridge3 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6840818355 : Int) * (6840818355 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P01AtanDown ^ 2) = (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) := pow_two q11EdgeS001G017082P01AtanDown
  have hBridge10 : (q11EdgeS001G017082P01AtanDown ^ 2) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102482179317730855446629079938289854905102877366025398765625 : Int) * (46796795766104906025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (4795837615197191062957930123093393679729605897292755708284193820977291625390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P01AtanP3 * (q11EdgeS001G017082P01AtanDown ^ 2)) = N3.frac (4795837615197191062957930123093393679729605897292755708284193820977291625390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4795837615197191062957930123093393679729605897292755708284193820977291625390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (4795837615197191062957930123093393679729605897292755708284193820977291625390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P01AtanP3 * (q11EdgeS001G017082P01AtanDown ^ 2)) = q11EdgeS001G017082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P01AtanDown ^ 2) 3 q11EdgeS001G017082P01AtanP3 q11EdgeS001G017082P01AtanP4 q11EdgeS001G017082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c46db49cab95c17f : q11EdgeS001G017082P01AtanP5 = N3.frac (224429833405786560250878520726081225365583069913978817221407633788885637061315547375779269541015625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanP5_exact : (q11EdgeS001G017082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G017082P01AtanP5 = N3.frac (224429833405786560250878520726081225365583069913978817221407633788885637061315547375779269541015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c46db49cab95c17f
  have hBridge2 : q11EdgeS001G017082P01AtanP4 = N3.frac (4795837615197191062957930123093393679729605897292755708284193820977291625390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7c0b50d04d87270e
  have hBridge3 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6840818355 : Int) * (6840818355 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P01AtanDown ^ 2) = (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) := pow_two q11EdgeS001G017082P01AtanDown
  have hBridge10 : (q11EdgeS001G017082P01AtanDown ^ 2) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4795837615197191062957930123093393679729605897292755708284193820977291625390625 : Int) * (46796795766104906025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (224429833405786560250878520726081225365583069913978817221407633788885637061315547375779269541015625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P01AtanP4 * (q11EdgeS001G017082P01AtanDown ^ 2)) = N3.frac (224429833405786560250878520726081225365583069913978817221407633788885637061315547375779269541015625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (224429833405786560250878520726081225365583069913978817221407633788885637061315547375779269541015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (224429833405786560250878520726081225365583069913978817221407633788885637061315547375779269541015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P01AtanP4 * (q11EdgeS001G017082P01AtanDown ^ 2)) = q11EdgeS001G017082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P01AtanDown ^ 2) 4 q11EdgeS001G017082P01AtanP4 q11EdgeS001G017082P01AtanP5 q11EdgeS001G017082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a8dcc3bbce80e22 : q11EdgeS001G017082P01AtanP6 = N3.frac (10502597077711541904362029136528963801327462903451998389632429251100701338054631771188535027153464947784795273681640625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanP6_exact : (q11EdgeS001G017082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G017082P01AtanP6 = N3.frac (10502597077711541904362029136528963801327462903451998389632429251100701338054631771188535027153464947784795273681640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6a8dcc3bbce80e22
  have hBridge2 : q11EdgeS001G017082P01AtanP5 = N3.frac (224429833405786560250878520726081225365583069913978817221407633788885637061315547375779269541015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c46db49cab95c17f
  have hBridge3 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6840818355 : Int) * (6840818355 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (46796795766104906025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P01AtanDown ^ 2) = (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanDown) := pow_two q11EdgeS001G017082P01AtanDown
  have hBridge10 : (q11EdgeS001G017082P01AtanDown ^ 2) = N3.frac (46796795766104906025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (224429833405786560250878520726081225365583069913978817221407633788885637061315547375779269541015625 : Int) * (46796795766104906025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (10502597077711541904362029136528963801327462903451998389632429251100701338054631771188535027153464947784795273681640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P01AtanP5 * (q11EdgeS001G017082P01AtanDown ^ 2)) = N3.frac (10502597077711541904362029136528963801327462903451998389632429251100701338054631771188535027153464947784795273681640625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10502597077711541904362029136528963801327462903451998389632429251100701338054631771188535027153464947784795273681640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (10502597077711541904362029136528963801327462903451998389632429251100701338054631771188535027153464947784795273681640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P01AtanP5 * (q11EdgeS001G017082P01AtanDown ^ 2)) = q11EdgeS001G017082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P01AtanDown ^ 2) 5 q11EdgeS001G017082P01AtanP5 q11EdgeS001G017082P01AtanP6 q11EdgeS001G017082P01AtanP5_exact hBridge19
def q11EdgeS001G017082P01AtanSeries : QI := ⟨((44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615 : Rat) / (143 * 2 ^ 481)), ((44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801 : Rat) / (143 * 2 ^ 481))⟩
def q11EdgeS001G017082P01AtanShifted : QI := ⟨((44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615 : Rat) / (143 * 2 ^ 481)), ((44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801 : Rat) / (143 * 2 ^ 481))⟩
def q11EdgeS001G017082P01AtanPositive : QI := ⟨((129512440614170325223903508742678340576964637056983245416808347081670893001365548030364096455473236523268407467128098195067670898056549171628134400056575477537903 : Rat) / (13637542724609375 * 2 ^ 481)), ((129512440614247765173166413269037320868917903268778522141852211674302628981651279998162545494665084724039788197341390227765646358659621878498999248309957421048721 : Rat) / (13637542724609375 * 2 ^ 481))⟩
def q11EdgeS001G017082P01AtanValue : QI := ⟨((1672427405493 : Rat) / 1099511627776), ((1672427405495 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8597732a752970b7 : q11EdgeS001G017082P01AtanSeries.lo = N3.frac (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615) (((143 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c3c42bc0564b5d6b : q11EdgeS001G017082P01AtanSeries.hi = N3.frac (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801) (((143 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanSeries_exact : atser q11EdgeS001G017082P01AtanRatio = q11EdgeS001G017082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082P01AtanRatio q11EdgeS001G017082P01AtanDown q11EdgeS001G017082P01AtanUp q11EdgeS001G017082P01AtanH0 q11EdgeS001G017082P01AtanP6 q11EdgeS001G017082P01AtanSeries
    q11EdgeS001G017082P01AtanDown_exact q11EdgeS001G017082P01AtanUp_exact q11EdgeS001G017082P01AtanH0_exact q11EdgeS001G017082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P01AtanDown = N3.frac (6840818355) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G017082P01AtanUp = N3.frac (54726546841) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082P01AtanH0 = N3.frac (26432170352336882227061086285682068606919476550342075519977582260366330797104934306859051276647909590790408589239) (((11 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f058e0761aac0af2
  have hBridge7 : q11EdgeS001G017082P01AtanP6 = N3.frac (10502597077711541904362029136528963801327462903451998389632429251100701338054631771188535027153464947784795273681640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6a8dcc3bbce80e22
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (6840818355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6840818355 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (6840818355 : Int) * (26432170352336882227061086285682068606919476550342075519977582260366330797104934306859051276647909590790408589239 : Int) * (((11 * 2 ^ 407 : Nat) : Int) : Int) = (180817676108752961082352756769332668620584035192572151745858813915236384740837215467430600371179202801059566035215806681845 : Int) * 137438953472 * ((11 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanH0) = N3.frac (180817676108752961082352756769332668620584035192572151745858813915236384740837215467430600371179202801059566035215806681845) (((11 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6840818355 : Int) * (10502597077711541904362029136528963801327462903451998389632429251100701338054631771188535027153464947784795273681640625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (71846358864378477254711423482212136561251481595516023445227963724168581666737185013112690579311846416655344098118615614013671875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanP6) = N3.frac (71846358864378477254711423482212136561251481595516023445227963724168581666737185013112690579311846416655344098118615614013671875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (71846358864378477254711423482212136561251481595516023445227963724168581666737185013112690579311846416655344098118615614013671875 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (71846358864378477254711423482212136561251481595516023445227963724168581666737185013112690579311846416655344098118615614013671875 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanP6) / (13 : Rat)) = N3.frac (71846358864378477254711423482212136561251481595516023445227963724168581666737185013112690579311846416655344098118615614013671875) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((180817676108752961082352756769332668620584035192572151745858813915236384740837215467430600371179202801059566035215806681845 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (71846358864378477254711423482212136561251481595516023445227963724168581666737185013112690579311846416655344098118615614013671875 : Int) * ((11 * 2 ^ 407 : Nat) : Int)) * (((143 * 2 ^ 481 : Nat) : Int) : Int) = (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615 : Int) * ((11 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanH0) - ((q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanP6) / (13 : Rat))) = N3.frac (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615) (((143 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((180817676108752961082352756769332668620584035192572151745858813915236384740837215467430600371179202801059566035215806681845 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (71846358864378477254711423482212136561251481595516023445227963724168581666737185013112690579311846416655344098118615614013671875 : Int) * ((11 * 2 ^ 407 : Nat) : Int)) * (((143 * 2 ^ 481 : Nat) : Int) : Int) = (44402141324650429424594459016068442791487830900791293056999153155510955743609632859209514685319103914014088392849881093133335537599977978994944865 : Int) * ((11 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanH0) + ((q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanP6) / (13 : Rat))) = N3.frac (44402141324650429424594459016068442791487830900791293056999153155510955743609632859209514685319103914014088392849881093133335537599977978994944865) (((143 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54726546841 : Int) * 137438953472 - (6840818355 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G017082P01AtanUp - q11EdgeS001G017082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((44402141324650429424594459016068442791487830900791293056999153155510955743609632859209514685319103914014088392849881093133335537599977978994944865 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 481 : Nat) : Int)) * (((143 * 2 ^ 481 : Nat) : Int) : Int) = (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801 : Int) * ((143 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanH0) + ((q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P01AtanUp - q11EdgeS001G017082P01AtanDown)) = N3.frac (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801) (((143 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082P01AtanSeries.lo = N3.frac (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615) (((143 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8597732a752970b7
  have hBridge52 : q11EdgeS001G017082P01AtanSeries.hi = N3.frac (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801) (((143 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c3c42bc0564b5d6b
  have hInt53 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615 : Int) * ((143 * 2 ^ 481 : Nat) : Int) = (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615 : Int) * ((143 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanH0) - ((q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanP6) / (13 : Rat))) = q11EdgeS001G017082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801 : Int) * ((143 * 2 ^ 481 : Nat) : Int) = (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801 : Int) * ((143 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanH0) + ((q11EdgeS001G017082P01AtanDown * q11EdgeS001G017082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P01AtanUp - q11EdgeS001G017082P01AtanDown)) = q11EdgeS001G017082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_778476904388cfd2 : q11EdgeS001G017082P01AtanShifted.lo = N3.frac (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615) (((143 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f61e9637f57596c5 : q11EdgeS001G017082P01AtanShifted.hi = N3.frac (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801) (((143 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanShifted_exact : atanS q11EdgeS001G017082P01AtanReduced = q11EdgeS001G017082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082P01AtanReduced q11EdgeS001G017082P01AtanRatio q11EdgeS001G017082P01AtanIndex q11EdgeS001G017082P01AtanSeries q11EdgeS001G017082P01AtanShifted
    q11EdgeS001G017082P01AtanIndex_exact q11EdgeS001G017082P01AtanRatio_exact q11EdgeS001G017082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P01AtanSeries.lo = N3.frac (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615) (((143 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8597732a752970b7
  have hBridge5 : q11EdgeS001G017082P01AtanSeries.hi = N3.frac (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801) (((143 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c3c42bc0564b5d6b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 481 : Nat) : Int) + (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615 : Int) * 1) * (((143 * 2 ^ 481 : Nat) : Int) : Int) = (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615 : Int) * 1 * ((143 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082P01AtanSeries.lo) = N3.frac (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615) (((143 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 481 : Nat) : Int) + (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801 : Int) * 1) * (((143 * 2 ^ 481 : Nat) : Int) : Int) = (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801 : Int) * 1 * ((143 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082P01AtanSeries.hi) = N3.frac (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801) (((143 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082P01AtanShifted.lo = N3.frac (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615) (((143 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_778476904388cfd2
  have hBridge17 : q11EdgeS001G017082P01AtanShifted.hi = N3.frac (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801) (((143 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f61e9637f57596c5
  have hInt18 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615 : Int) * ((143 * 2 ^ 481 : Nat) : Int) = (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615 : Int) * ((143 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082P01AtanSeries.lo) = q11EdgeS001G017082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801 : Int) * ((143 * 2 ^ 481 : Nat) : Int) = (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801 : Int) * ((143 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082P01AtanSeries.hi) = q11EdgeS001G017082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fd9f202818b9bee0 : q11EdgeS001G017082P01AtanPositive.lo = N3.frac (129512440614170325223903508742678340576964637056983245416808347081670893001365548030364096455473236523268407467128098195067670898056549171628134400056575477537903) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b76e2c5af8924f4 : q11EdgeS001G017082P01AtanPositive.hi = N3.frac (129512440614247765173166413269037320868917903268778522141852211674302628981651279998162545494665084724039788197341390227765646358659621878498999248309957421048721) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P01AtanPositive_exact : atanP q11EdgeS001G017082P01AtanMagnitude = q11EdgeS001G017082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082P01AtanMagnitude q11EdgeS001G017082P01AtanReduced q11EdgeS001G017082P01AtanShifted q11EdgeS001G017082P01AtanPositive
    q11EdgeS001G017082P01AtanReduced_exact q11EdgeS001G017082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P01AtanMagnitude = N3.frac (181283675855796490601) (9023123837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9023123837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9023123837499999999 rfl
  have hInt7 : (1 : Int) * 9023123837500000000 < (181283675855796490601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172260552018296490600 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082P01AtanShifted.lo = N3.frac (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615) (((143 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_778476904388cfd2
  have hBridge24 : q11EdgeS001G017082P01AtanShifted.hi = N3.frac (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801) (((143 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f61e9637f57596c5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 481 : Nat) : Int) - (44402141325462444561893457339104015483112710966514501764642016300981683075506753313898701427785082978483371126249795472740336033260098666751912801 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) = (129512440614170325223903508742678340576964637056983245416808347081670893001365548030364096455473236523268407467128098195067670898056549171628134400056575477537903 : Int) * 100000000000000000000 * ((143 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P01AtanShifted.hi) = N3.frac (129512440614170325223903508742678340576964637056983245416808347081670893001365548030364096455473236523268407467128098195067670898056549171628134400056575477537903) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 481 : Nat) : Int) - (44402141324650427843974563999741943187836514292124288709466558054158439948594430927500718017101033625534895647989259926715765378990434470694163615 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) = (129512440614247765173166413269037320868917903268778522141852211674302628981651279998162545494665084724039788197341390227765646358659621878498999248309957421048721 : Int) * 200000000000000000000 * ((143 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P01AtanShifted.lo) = N3.frac (129512440614247765173166413269037320868917903268778522141852211674302628981651279998162545494665084724039788197341390227765646358659621878498999248309957421048721) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082P01AtanPositive.lo = N3.frac (129512440614170325223903508742678340576964637056983245416808347081670893001365548030364096455473236523268407467128098195067670898056549171628134400056575477537903) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fd9f202818b9bee0
  have hBridge46 : q11EdgeS001G017082P01AtanPositive.hi = N3.frac (129512440614247765173166413269037320868917903268778522141852211674302628981651279998162545494665084724039788197341390227765646358659621878498999248309957421048721) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8b76e2c5af8924f4
  have hInt47 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (129512440614170325223903508742678340576964637056983245416808347081670893001365548030364096455473236523268407467128098195067670898056549171628134400056575477537903 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) = (129512440614170325223903508742678340576964637056983245416808347081670893001365548030364096455473236523268407467128098195067670898056549171628134400056575477537903 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P01AtanShifted.hi) = q11EdgeS001G017082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (129512440614247765173166413269037320868917903268778522141852211674302628981651279998162545494665084724039788197341390227765646358659621878498999248309957421048721 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) = (129512440614247765173166413269037320868917903268778522141852211674302628981651279998162545494665084724039788197341390227765646358659621878498999248309957421048721 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P01AtanShifted.lo) = q11EdgeS001G017082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082P01AtanValue_exact : atanI q11EdgeS001G017082P01AtanArgument = q11EdgeS001G017082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082P01AtanArgument q11EdgeS001G017082P01AtanMagnitude q11EdgeS001G017082P01AtanPositive q11EdgeS001G017082P01AtanValue
    q11EdgeS001G017082P01AtanMagnitude_exact q11EdgeS001G017082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P01AtanArgument = N3.frac (181283675855796490601) (9023123837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9023123837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9023123837499999999 rfl
  have hInt7 : (0 : Int) * 9023123837500000000 ≤ (181283675855796490601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181283675855796490601 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P01AtanPositive.lo = N3.frac (129512440614170325223903508742678340576964637056983245416808347081670893001365548030364096455473236523268407467128098195067670898056549171628134400056575477537903) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fd9f202818b9bee0
  have hBridge10 : q11EdgeS001G017082P01AtanPositive.hi = N3.frac (129512440614247765173166413269037320868917903268778522141852211674302628981651279998162545494665084724039788197341390227765646358659621878498999248309957421048721) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8b76e2c5af8924f4
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1672427405493 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) ≤ (129512440614170325223903508742678340576964637056983245416808347081670893001365548030364096455473236523268407467128098195067670898056549171628134400056575477537903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45790499979418479784214948851372845279054706148612257166961605550985391932272430392293907921100142861046670226057605767735395485761312520901689799904252267593728 rfl
  have hInt13 : (129512440614170325223903508742678340576964637056983245416808347081670893001365548030364096455473236523268407467128098195067670898056549171628134400056575477537903 : Int) * 1099511627776 < ((1672427405493 : Int)+1) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39355458481424966773319918217952178700523223233920029395549732726150105857344437374506738429394118284708191825021409405995275542783728525011910200095747732406271 rfl
  have hBridge14 : (rdn q11EdgeS001G017082P01AtanPositive.lo) = N3.frac (1672427405493) 1099511627776 := root129_rdn_cert (1672427405493 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1672427405495 : Int)-1) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) < (129512440614247765173166413269037320868917903268778522141852211674302628981651279998162545494665084724039788197341390227765646358659621878498999248309957421048721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45790666187522040377320801103087268350362659987425913850701430674482095644367880795505496350643567227148034718381406261392555016079380206963301006530231712874495 rfl
  have hInt17 : (129512440614247765173166413269037320868917903268778522141852211674302628981651279998162545494665084724039788197341390227765646358659621878498999248309957421048721 : Int) * 1099511627776 ≤ (1672427405495 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39355292273321406180214065966237755629215269395106372711809907602653402145248986971295149999850693918606827332697608912338116012465660838950298993469768287125504 rfl
  have hBridge18 : (rup q11EdgeS001G017082P01AtanPositive.hi) = N3.frac (1672427405495) 1099511627776 := root129_rup_cert (1672427405495 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082P01AtanValue.lo = N3.frac (1672427405493) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G017082P01AtanValue.hi = N3.frac (1672427405495) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672427405493 : Int) * 1099511627776 = (1672427405493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082P01AtanPositive.lo) = q11EdgeS001G017082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672427405495 : Int) * 1099511627776 = (1672427405495 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082P01AtanPositive.hi) = q11EdgeS001G017082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082P01 : EV := ⟨⟨((-241500020115 : Rat) / 549755813888), ((-483000040227 : Rat) / 1099511627776)⟩, ⟨((1555837826631 : Rat) / 2199023255552), ((1555837826633 : Rat) / 2199023255552)⟩, ⟨((1672427405493 : Rat) / 1099511627776), ((1672427405495 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G017082P01AtU_exact : edge q11EdgeS001G017082P01U q11EdgeS001G017082Y = q11EdgeS001G017082P01 := by
  refine q11Edge082_exact q11EdgeS001G017082P01U q11EdgeS001G017082Y q11EdgeS001G017082P01LogArgument q11EdgeS001G017082P01AtanArgument q11EdgeS001G017082P01LogValue q11EdgeS001G017082P01AtanValue q11EdgeS001G017082P01
    q11EdgeS001G017082P01LogArgument_exact q11EdgeS001G017082P01AtanArgument_exact q11EdgeS001G017082P01LogValue_exact q11EdgeS001G017082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P01U = N3.frac (1268985730990575434207) (626217191564022402500) := rfl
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
  have hInt17 : 0 < (626217191564022402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626217191564022402499 rfl
  have hInt18 : (0 : Int) * 626217191564022402500 ≤ (1268985730990575434207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268985730990575434207 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082P01LogValue.lo = N3.frac (1555837826631) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G017082P01LogValue.hi = N3.frac (1555837826633) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1555837826631 : Int) * (2199023255552 : Int) = (1555837826631 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.lo) = N3.frac (1555837826631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1555837826633 : Int) * (2199023255552 : Int) = (1555837826633 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.hi) = N3.frac (1555837826633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082P01AtanValue.lo = N3.frac (1672427405493) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G017082P01AtanValue.hi = N3.frac (1672427405495) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1555837826631 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-643185428921 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.lo) - (1 : Rat)) = N3.frac (-643185428921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1268985730990575434207 : Int) * (-643185428921 : Int) * (1377066167275746974181810503680000 : Int) = (-816193131681801982859035110500647 : Int) * 626217191564022402500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.lo) - (1 : Rat))) = N3.frac (-816193131681801982859035110500647) (1377066167275746974181810503680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (331025520979746868793704448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (1672427405493 : Int) * (331025520979746868793704448 : Int) = (50785402462954407296015625 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082P01AtanValue.lo) = N3.frac (50785402462954407296015625) (331025520979746868793704448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (331025520979746868793704448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-816193131681801982859035110500647 : Int) * 331025520979746868793704448 + (50785402462954407296015625 : Int) * 1377066167275746974181810503680000) * (1377066167275746974181810503680000 : Int) = (-604925857435911648507610110500647 : Int) * 1377066167275746974181810503680000 * 331025520979746868793704448 := rfl
  have hBridge57 : ((q11EdgeS001G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P01AtanValue.lo)) = N3.frac (-604925857435911648507610110500647) (1377066167275746974181810503680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1555837826633 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-643185428919 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.hi) - (1 : Rat)) = N3.frac (-643185428919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1268985730990575434207 : Int) * (-643185428919 : Int) * (1377066167275746974181810503680000 : Int) = (-816193131679264011397053959632233 : Int) * 626217191564022402500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.hi) - (1 : Rat))) = N3.frac (-816193131679264011397053959632233) (1377066167275746974181810503680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (1672427405495 : Int) * (4303331772736709294318157824 : Int) = (660210232019196818183984375 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082P01AtanValue.hi) = N3.frac (660210232019196818183984375) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-816193131679264011397053959632233 : Int) * 4303331772736709294318157824 + (660210232019196818183984375 : Int) * 1377066167275746974181810503680000) * (1377066167275746974181810503680000 : Int) = (-604925857433121029578178959632233 : Int) * 1377066167275746974181810503680000 * 4303331772736709294318157824 := rfl
  have hBridge77 : ((q11EdgeS001G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P01AtanValue.hi)) = N3.frac (-604925857433121029578178959632233) (1377066167275746974181810503680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1377066167275746974181810503680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-483000040230 : Int) * 1377066167275746974181810503680000 ≤ (-604925857435911648507610110500647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405967783993290891554949775228928 rfl
  have hInt80 : (-604925857435911648507610110500647 : Int) * 1099511627776 < ((-483000040230 : Int)+1) * 1377066167275746974181810503680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 971098383282456082626860728451071 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P01AtanValue.lo))) = N3.frac (-483000040230) 1099511627776 := root129_rdn_cert (-483000040230 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377066167275746974181810503680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-483000040227 : Int)-1) * 1377066167275746974181810503680000 < (-604925857433121029578178959632233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 720153411043160108242241891336191 rfl
  have hInt84 : (-604925857433121029578178959632233 : Int) * 1099511627776 ≤ (-483000040227 : Int) * 1377066167275746974181810503680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656912756232586865939568612343808 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P01AtanValue.hi))) = N3.frac (-483000040227) 1099511627776 := root129_rup_cert (-483000040227 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082P01.g.lo = N3.frac (-241500020115) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-483000040230 : Int) * 549755813888 = (-241500020115 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P01AtanValue.lo))) = q11EdgeS001G017082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082P01.g.hi = N3.frac (-483000040227) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-483000040227 : Int) * 1099511627776 = (-483000040227 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P01AtanValue.hi))) = q11EdgeS001G017082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082P01.l.lo = N3.frac (1555837826631) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1555837826631 : Int) * 2199023255552 = (1555837826631 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.lo) = q11EdgeS001G017082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082P01.l.hi = N3.frac (1555837826633) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1555837826633 : Int) * 2199023255552 = (1555837826633 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P01LogValue.hi) = q11EdgeS001G017082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082P01.a.lo = N3.frac (1672427405493) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1672427405493 : Int) * 1099511627776 = (1672427405493 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G017082P01AtanValue.lo = q11EdgeS001G017082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082P01.a.hi = N3.frac (1672427405495) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1672427405495 : Int) * 1099511627776 = (1672427405495 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G017082P01AtanValue.hi = q11EdgeS001G017082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082P01_exact : edge (q11EdgeS001G017082X - pinnedEdge 1) q11EdgeS001G017082Y = q11EdgeS001G017082P01 := by
  rw [q11EdgeS001G017082P01U_exact]
  exact q11EdgeS001G017082P01AtU_exact

end Li2Lean.P0.Q11Data
end
