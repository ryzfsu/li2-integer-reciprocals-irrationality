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
def q11EdgeS001G017082E2U : Rat := ((502765589398078060289 : Rat) / 1252434383128044805000)
def q11EdgeS001G017082E2LogArgument : Rat := ((268730923585021524432444332525452718763521 : Rat) / 1568591884041326121709456102087488025000000)
def q11EdgeS001G017082E2AtanArgument : Rat := ((502765589398078060289 : Rat) / 126323733725000000000)
theorem q11EdgeS001G017082E2U_exact : q11EdgeS001G017082X - 2 = q11EdgeS001G017082E2U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 1 - (2 : Int) * 1252434383128044805000) * (1252434383128044805000 : Int) = (502765589398078060289 : Int) * 1252434383128044805000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082X - (2 : Rat)) = N3.frac (502765589398078060289) (1252434383128044805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082E2U = N3.frac (502765589398078060289) (1252434383128044805000) := rfl
  have hInt9 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (502765589398078060289 : Int) * 1252434383128044805000 = (502765589398078060289 : Int) * 1252434383128044805000 := rfl
  have hBridge12 : (q11EdgeS001G017082X - (2 : Rat)) = q11EdgeS001G017082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082E2LogArgument_exact : q11EdgeS001G017082E2U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082E2LogArgument := by
  have hBridge1 : q11EdgeS001G017082E2U = N3.frac (502765589398078060289) (1252434383128044805000) := rfl
  have hInt2 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (502765589398078060289 : Int) * (502765589398078060289 : Int) * (1568591884041326121709456102087488025000000 : Int) = (252773237882796822056819332525452718763521 : Int) * 1252434383128044805000 * 1252434383128044805000 := rfl
  have hBridge6 : (q11EdgeS001G017082E2U * q11EdgeS001G017082E2U) = N3.frac (252773237882796822056819332525452718763521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2U ^ 2) = (q11EdgeS001G017082E2U * q11EdgeS001G017082E2U) := pow_two q11EdgeS001G017082E2U
  have hBridge8 : (q11EdgeS001G017082E2U ^ 2) = N3.frac (252773237882796822056819332525452718763521) (1568591884041326121709456102087488025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((252773237882796822056819332525452718763521 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 1568591884041326121709456102087488025000000) * (1568591884041326121709456102087488025000000 : Int) = (268730923585021524432444332525452718763521 : Int) * 1568591884041326121709456102087488025000000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082E2U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (268730923585021524432444332525452718763521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082E2LogArgument = N3.frac (268730923585021524432444332525452718763521) (1568591884041326121709456102087488025000000) := rfl
  have hInt23 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268730923585021524432444332525452718763521 : Int) * 1568591884041326121709456102087488025000000 = (268730923585021524432444332525452718763521 : Int) * 1568591884041326121709456102087488025000000 := rfl
  have hBridge26 : ((q11EdgeS001G017082E2U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082E2AtanArgument_exact : q11EdgeS001G017082E2U / q11EdgeS001G017082Y = q11EdgeS001G017082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G017082E2U = N3.frac (502765589398078060289) (1252434383128044805000) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (502765589398078060289 : Int) * 250486876625608961 * (126323733725000000000 : Int) = (502765589398078060289 : Int) * 1252434383128044805000 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082E2U / q11EdgeS001G017082Y) = N3.frac (502765589398078060289) (126323733725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082E2AtanArgument = N3.frac (502765589398078060289) (126323733725000000000) := rfl
  have hInt10 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (502765589398078060289 : Int) * 126323733725000000000 = (502765589398078060289 : Int) * 126323733725000000000 := rfl
  have hBridge13 : (q11EdgeS001G017082E2U / q11EdgeS001G017082Y) = q11EdgeS001G017082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082E2LogK : Int := -2
def q11EdgeS001G017082E2LogDown : Rat := ((188368165251 : Rat) / 274877906944)
def q11EdgeS001G017082E2LogUp : Rat := ((753472661005 : Rat) / 1099511627776)
def q11EdgeS001G017082E2LogY : Rat := ((-86509741693 : Rat) / 463246072195)
theorem q11EdgeS001G017082E2LogK_exact : logRed q11EdgeS001G017082E2LogArgument = q11EdgeS001G017082E2LogK := by
  have hBridge1 : q11EdgeS001G017082E2LogArgument = N3.frac (268730923585021524432444332525452718763521) (1568591884041326121709456102087488025000000) := rfl
  have hInt2 : (1568591884041326121709456102087488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-48863108728427667791632576572119874221119 : Int) * 268730923585021524432444332525452718763521 + (8371220373775530633290270531336860420665 : Int) * 1568591884041326121709456102087488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082E2LogArgument.num = (268730923585021524432444332525452718763521 : Int) ∧ q11EdgeS001G017082E2LogArgument.den = (1568591884041326121709456102087488025000000 : Nat) := N3.canonical hInt2 (-48863108728427667791632576572119874221119) (8371220373775530633290270531336860420665) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 268730923585021524432444332525452718763521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (268730923585021524432444332525452718763521 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 268730923585021524432444332525452718763521 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1568591884041326121709456102087488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1568591884041326121709456102087488025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1568591884041326121709456102087488025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (196073985505165765213682012760936003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (268730923585021524432444332525452718763521 : Int) * 8 * (196073985505165765213682012760936003125000 : Int) = (268730923585021524432444332525452718763521 : Int) * 1568591884041326121709456102087488025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G017082E2LogArgument / pow2z (-3 : Int)) = N3.frac (268730923585021524432444332525452718763521) (196073985505165765213682012760936003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (196073985505165765213682012760936003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196073985505165765213682012760936003124999 rfl
  have hInt42 : (4 : Int) * 196073985505165765213682012760936003125000 < (268730923585021524432444332525452718763521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21896828734401512442604946532614143790562 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G017082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G017082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 268730923585021524432444332525452718763521 : Int) - (Nat.log2 1568591884041326121709456102087488025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G017082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G017082E2LogDown_exact : rdn (q11EdgeS001G017082E2LogArgument / pow2z q11EdgeS001G017082E2LogK) = q11EdgeS001G017082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G017082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G017082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G017082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G017082E2LogArgument = N3.frac (268730923585021524432444332525452718763521) (1568591884041326121709456102087488025000000) := rfl
  have hInt11 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (268730923585021524432444332525452718763521 : Int) * 4 * (392147971010331530427364025521872006250000 : Int) = (268730923585021524432444332525452718763521 : Int) * 1568591884041326121709456102087488025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082E2LogArgument / pow2z q11EdgeS001G017082E2LogK) = N3.frac (268730923585021524432444332525452718763521) (392147971010331530427364025521872006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (392147971010331530427364025521872006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (753472661004 : Int) * 392147971010331530427364025521872006250000 ≤ (268730923585021524432444332525452718763521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240937253364056954220069406320093444159296 rfl
  have hInt19 : (268730923585021524432444332525452718763521 : Int) * 1099511627776 < ((753472661004 : Int)+1) * 392147971010331530427364025521872006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151210717646274576207294619201778562090703 rfl
  have hBridge20 : (rdn (q11EdgeS001G017082E2LogArgument / pow2z q11EdgeS001G017082E2LogK)) = N3.frac (753472661004) 1099511627776 := root129_rdn_cert (753472661004 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G017082E2LogDown = N3.frac (188368165251) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (753472661004 : Int) * 274877906944 = (188368165251 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G017082E2LogArgument / pow2z q11EdgeS001G017082E2LogK)) = q11EdgeS001G017082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G017082E2LogUp_exact : rup (q11EdgeS001G017082E2LogArgument / pow2z q11EdgeS001G017082E2LogK) = q11EdgeS001G017082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G017082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G017082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G017082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G017082E2LogArgument = N3.frac (268730923585021524432444332525452718763521) (1568591884041326121709456102087488025000000) := rfl
  have hInt18 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (268730923585021524432444332525452718763521 : Int) * 4 * (392147971010331530427364025521872006250000 : Int) = (268730923585021524432444332525452718763521 : Int) * 1568591884041326121709456102087488025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G017082E2LogArgument / pow2z q11EdgeS001G017082E2LogK) = N3.frac (268730923585021524432444332525452718763521) (392147971010331530427364025521872006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (392147971010331530427364025521872006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((753472661005 : Int)-1) * 392147971010331530427364025521872006250000 < (268730923585021524432444332525452718763521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240937253364056954220069406320093444159295 rfl
  have hInt26 : (268730923585021524432444332525452718763521 : Int) * 1099511627776 ≤ (753472661005 : Int) * 392147971010331530427364025521872006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151210717646274576207294619201778562090704 rfl
  have hBridge27 : (rup (q11EdgeS001G017082E2LogArgument / pow2z q11EdgeS001G017082E2LogK)) = N3.frac (753472661005) 1099511627776 := root129_rup_cert (753472661005 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G017082E2LogUp = N3.frac (753472661005) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (753472661005 : Int) * 1099511627776 = (753472661005 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G017082E2LogArgument / pow2z q11EdgeS001G017082E2LogK)) = q11EdgeS001G017082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G017082E2LogY_exact : logCoordinate q11EdgeS001G017082E2LogDown = q11EdgeS001G017082E2LogY := by
  have hBridge1 : q11EdgeS001G017082E2LogDown = N3.frac (188368165251) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((188368165251 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-86509741693 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082E2LogDown - (1 : Rat)) = N3.frac (-86509741693) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((188368165251 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (463246072195 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082E2LogDown + (1 : Rat)) = N3.frac (463246072195) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-86509741693 : Int) * 274877906944 * (463246072195 : Int) = (-86509741693 : Int) * 274877906944 * (463246072195 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082E2LogDown - (1 : Rat)) / (q11EdgeS001G017082E2LogDown + (1 : Rat))) = N3.frac (-86509741693) (463246072195) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082E2LogDown = ((q11EdgeS001G017082E2LogDown - (1 : Rat)) / (q11EdgeS001G017082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082E2LogDown = N3.frac (-86509741693) (463246072195) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt23 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-86509741693 : Int) * 463246072195 = (-86509741693 : Int) * 463246072195 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082E2LogDown = q11EdgeS001G017082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082E2LogH0 : Rat := ((319137062347124633057855918580216584938137349745587318415831773610858919016950607562884931606529437424227608552108091612 : Rat) / 315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125)
def q11EdgeS001G017082E2LogH1 : Rat := ((500411733315790714797736825136652572540219001534016569138717726091233659039889653569475827380263 : Rat) / 1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125)
def q11EdgeS001G017082E2LogH2 : Rat := ((1404798168442698035182796165607999570862385621185002736072814518966054112 : Rat) / 6848630075273983059491998092413654055739603930437807601913222359237078125)
def q11EdgeS001G017082E2LogH3 : Rat := ((4686324971671576463162121176571556806364674255263 : Rat) / 31913924797410635583992679734131756897966221133125)
def q11EdgeS001G017082E2LogH4 : Rat := ((2427921576115152915854516 : Rat) / 21245095417005420059684475)
def q11EdgeS001G017082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082E2LogP1 : Rat := ((7483935407789582506249 : Rat) / 214596923404095152118025)
def q11EdgeS001G017082E2LogP2 : Rat := ((56009289187966624600152820250860452124050001 : Rat) / 46051839534503081650783087639439764643529900625)
def q11EdgeS001G017082E2LogP3 : Rat := ((419169902518949655109620614590274761189286155409150082237770956249 : Rat) / 9882583081203438758285711533064435866868115339737096106656886521265625)
def q11EdgeS001G017082E2LogP4 : Rat := ((3137040475341275034500389470765766496822712929722809390711410282188422658309306748100001 : Rat) / 2120771924511621008064978245972432418589232539822933328795550468454370729317637998422375390625)
def q11EdgeS001G017082E2LogP5 : Rat := ((23477408289075630919947129540889942748959698924342030465135213573353025769693726616729588847841933908459406249 : Rat) / 455111130241975799516062639058515819514489827457916342140760893719622174017665993056609501760227815314469605478515625)
def q11EdgeS001G017082E2LogP6 : Rat := ((175703407177745756419775689088364668858611748917544859690476553752074674416306273262403143454086572931267601739528552471563872150001 : Rat) / 97665448356888453422349430049791164124388250843263421642080660437336298291211542025185361128184562994447317742092806660132954405351806640625)
theorem q11EdgeS001G017082E2LogH6_exact : hsum (q11EdgeS001G017082E2LogY ^ 2) 6 0 = q11EdgeS001G017082E2LogH6 := by
  have hBridge1 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt2 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge6 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge8 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082E2LogH5_exact : hsum (q11EdgeS001G017082E2LogY ^ 2) 5 1 = q11EdgeS001G017082E2LogH5 := by
  have hBridge1 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt2 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge6 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge8 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7483935407789582506249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 214596923404095152118025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH6)) = q11EdgeS001G017082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082E2LogY ^ 2) 5 0 q11EdgeS001G017082E2LogH6 q11EdgeS001G017082E2LogH5 q11EdgeS001G017082E2LogH6_exact hBridge32
theorem q11EdgeS001G017082E2LogH4_exact : hsum (q11EdgeS001G017082E2LogY ^ 2) 4 2 = q11EdgeS001G017082E2LogH4 := by
  have hBridge1 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt2 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge6 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge8 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E2LogH4 = N3.frac (2427921576115152915854516) (21245095417005420059684475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2360566157445046673298275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7483935407789582506249 : Int) * (1 : Int) * (2360566157445046673298275 : Int) = (7483935407789582506249 : Int) * 214596923404095152118025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH5) = N3.frac (7483935407789582506249) (2360566157445046673298275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2360566157445046673298275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21245095417005420059684475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2360566157445046673298275 + (7483935407789582506249 : Int) * 9) * (21245095417005420059684475 : Int) = (2427921576115152915854516 : Int) * 9 * 2360566157445046673298275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH5)) = N3.frac (2427921576115152915854516) (21245095417005420059684475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21245095417005420059684475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21245095417005420059684475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2427921576115152915854516 : Int) * 21245095417005420059684475 = (2427921576115152915854516 : Int) * 21245095417005420059684475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH5)) = q11EdgeS001G017082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082E2LogY ^ 2) 4 1 q11EdgeS001G017082E2LogH5 q11EdgeS001G017082E2LogH4 q11EdgeS001G017082E2LogH5_exact hBridge32
theorem q11EdgeS001G017082E2LogH3_exact : hsum (q11EdgeS001G017082E2LogY ^ 2) 3 3 = q11EdgeS001G017082E2LogH3 := by
  have hBridge1 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt2 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge6 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge8 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E2LogH3 = N3.frac (4686324971671576463162121176571556806364674255263) (31913924797410635583992679734131756897966221133125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082E2LogH4 = N3.frac (2427921576115152915854516) (21245095417005420059684475) := rfl
  have hInt19 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21245095417005420059684475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4559132113915805083427525676304536699709460161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7483935407789582506249 : Int) * (2427921576115152915854516 : Int) * (4559132113915805083427525676304536699709460161875 : Int) = (18170408250824482819227928609574300950744870484 : Int) * 214596923404095152118025 * 21245095417005420059684475 := rfl
  have hBridge23 : ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH4) = N3.frac (18170408250824482819227928609574300950744870484) (4559132113915805083427525676304536699709460161875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4559132113915805083427525676304536699709460161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31913924797410635583992679734131756897966221133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4559132113915805083427525676304536699709460161875 + (18170408250824482819227928609574300950744870484 : Int) * 7) * (31913924797410635583992679734131756897966221133125 : Int) = (4686324971671576463162121176571556806364674255263 : Int) * 7 * 4559132113915805083427525676304536699709460161875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH4)) = N3.frac (4686324971671576463162121176571556806364674255263) (31913924797410635583992679734131756897966221133125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31913924797410635583992679734131756897966221133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31913924797410635583992679734131756897966221133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4686324971671576463162121176571556806364674255263 : Int) * 31913924797410635583992679734131756897966221133125 = (4686324971671576463162121176571556806364674255263 : Int) * 31913924797410635583992679734131756897966221133125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH4)) = q11EdgeS001G017082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082E2LogY ^ 2) 3 2 q11EdgeS001G017082E2LogH4 q11EdgeS001G017082E2LogH3 q11EdgeS001G017082E2LogH4_exact hBridge32
theorem q11EdgeS001G017082E2LogH2_exact : hsum (q11EdgeS001G017082E2LogY ^ 2) 2 4 = q11EdgeS001G017082E2LogH2 := by
  have hBridge1 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt2 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge6 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge8 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E2LogH2 = N3.frac (1404798168442698035182796165607999570862385621185002736072814518966054112) (6848630075273983059491998092413654055739603930437807601913222359237078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082E2LogH3 = N3.frac (4686324971671576463162121176571556806364674255263) (31913924797410635583992679734131756897966221133125) := rfl
  have hInt19 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31913924797410635583992679734131756897966221133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6848630075273983059491998092413654055739603930437807601913222359237078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7483935407789582506249 : Int) * (4686324971671576463162121176571556806364674255263 : Int) * (6848630075273983059491998092413654055739603930437807601913222359237078125 : Int) = (35072153387901423284396547125268759714464835097441215690170047118638487 : Int) * 214596923404095152118025 * 31913924797410635583992679734131756897966221133125 := rfl
  have hBridge23 : ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH3) = N3.frac (35072153387901423284396547125268759714464835097441215690170047118638487) (6848630075273983059491998092413654055739603930437807601913222359237078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6848630075273983059491998092413654055739603930437807601913222359237078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6848630075273983059491998092413654055739603930437807601913222359237078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6848630075273983059491998092413654055739603930437807601913222359237078125 + (35072153387901423284396547125268759714464835097441215690170047118638487 : Int) * 5) * (6848630075273983059491998092413654055739603930437807601913222359237078125 : Int) = (1404798168442698035182796165607999570862385621185002736072814518966054112 : Int) * 5 * 6848630075273983059491998092413654055739603930437807601913222359237078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH3)) = N3.frac (1404798168442698035182796165607999570862385621185002736072814518966054112) (6848630075273983059491998092413654055739603930437807601913222359237078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6848630075273983059491998092413654055739603930437807601913222359237078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6848630075273983059491998092413654055739603930437807601913222359237078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1404798168442698035182796165607999570862385621185002736072814518966054112 : Int) * 6848630075273983059491998092413654055739603930437807601913222359237078125 = (1404798168442698035182796165607999570862385621185002736072814518966054112 : Int) * 6848630075273983059491998092413654055739603930437807601913222359237078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH3)) = q11EdgeS001G017082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082E2LogY ^ 2) 2 3 q11EdgeS001G017082E2LogH3 q11EdgeS001G017082E2LogH2 q11EdgeS001G017082E2LogH3_exact hBridge32
theorem q11EdgeS001G017082E2LogH1_exact : hsum (q11EdgeS001G017082E2LogY ^ 2) 1 5 = q11EdgeS001G017082E2LogH1 := by
  have hBridge1 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt2 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge6 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge8 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E2LogH1 = N3.frac (500411733315790714797736825136652572540219001534016569138717726091233659039889653569475827380263) (1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082E2LogH2 = N3.frac (1404798168442698035182796165607999570862385621185002736072814518966054112) (6848630075273983059491998092413654055739603930437807601913222359237078125) := rfl
  have hInt19 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6848630075273983059491998092413654055739603930437807601913222359237078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7483935407789582506249 : Int) * (1404798168442698035182796165607999570862385621185002736072814518966054112 : Int) * (1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125 : Int) = (10513418753606261934726850317020683846106284834918970186945567878274020567515275933907112145888 : Int) * 214596923404095152118025 * 6848630075273983059491998092413654055739603930437807601913222359237078125 := rfl
  have hBridge23 : ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH2) = N3.frac (10513418753606261934726850317020683846106284834918970186945567878274020567515275933907112145888) (1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125 + (10513418753606261934726850317020683846106284834918970186945567878274020567515275933907112145888 : Int) * 3) * (1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125 : Int) = (500411733315790714797736825136652572540219001534016569138717726091233659039889653569475827380263 : Int) * 3 * 1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH2)) = N3.frac (500411733315790714797736825136652572540219001534016569138717726091233659039889653569475827380263) (1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (500411733315790714797736825136652572540219001534016569138717726091233659039889653569475827380263 : Int) * 1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125 = (500411733315790714797736825136652572540219001534016569138717726091233659039889653569475827380263 : Int) * 1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH2)) = q11EdgeS001G017082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082E2LogY ^ 2) 1 4 q11EdgeS001G017082E2LogH2 q11EdgeS001G017082E2LogH1 q11EdgeS001G017082E2LogH2_exact hBridge32
theorem q11EdgeS001G017082E2LogH0_exact : hsum (q11EdgeS001G017082E2LogY ^ 2) 0 6 = q11EdgeS001G017082E2LogH0 := by
  have hBridge1 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt2 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge6 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge8 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082E2LogH0 = N3.frac (319137062347124633057855918580216584938137349745587318415831773610858919016950607562884931606529437424227608552108091612) (315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082E2LogH1 = N3.frac (500411733315790714797736825136652572540219001534016569138717726091233659039889653569475827380263) (1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125) := rfl
  have hInt19 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7483935407789582506249 : Int) * (500411733315790714797736825136652572540219001534016569138717726091233659039889653569475827380263 : Int) * (315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125 : Int) = (3745049089435403993224509712665122014595899317251293312284474263160752422708074374654546886691561411300171955496763487 : Int) * 214596923404095152118025 * 1469694943686553358589029924458895666082338150097292796855316474638878915417123132906706145703125 := rfl
  have hBridge23 : ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH1) = N3.frac (3745049089435403993224509712665122014595899317251293312284474263160752422708074374654546886691561411300171955496763487) (315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125 + (3745049089435403993224509712665122014595899317251293312284474263160752422708074374654546886691561411300171955496763487 : Int) * 1) * (315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125 : Int) = (319137062347124633057855918580216584938137349745587318415831773610858919016950607562884931606529437424227608552108091612 : Int) * 1 * 315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH1)) = N3.frac (319137062347124633057855918580216584938137349745587318415831773610858919016950607562884931606529437424227608552108091612) (315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (319137062347124633057855918580216584938137349745587318415831773610858919016950607562884931606529437424227608552108091612 : Int) * 315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125 = (319137062347124633057855918580216584938137349745587318415831773610858919016950607562884931606529437424227608552108091612 : Int) * 315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082E2LogY ^ 2) * q11EdgeS001G017082E2LogH1)) = q11EdgeS001G017082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082E2LogY ^ 2) 0 5 q11EdgeS001G017082E2LogH1 q11EdgeS001G017082E2LogH0 q11EdgeS001G017082E2LogH1_exact hBridge32
theorem q11EdgeS001G017082E2LogP0_exact : (q11EdgeS001G017082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082E2LogP0 := by
  have hBridge1 : q11EdgeS001G017082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082E2LogP1_exact : (q11EdgeS001G017082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082E2LogP1 := by
  have hBridge1 : q11EdgeS001G017082E2LogP1 = N3.frac (7483935407789582506249) (214596923404095152118025) := rfl
  have hBridge2 : q11EdgeS001G017082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt4 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge8 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge10 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7483935407789582506249 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 1 * 214596923404095152118025 := rfl
  have hBridge15 : (q11EdgeS001G017082E2LogP0 * (q11EdgeS001G017082E2LogY ^ 2)) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7483935407789582506249 : Int) * 214596923404095152118025 = (7483935407789582506249 : Int) * 214596923404095152118025 := rfl
  have hBridge19 : (q11EdgeS001G017082E2LogP0 * (q11EdgeS001G017082E2LogY ^ 2)) = q11EdgeS001G017082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E2LogY ^ 2) 0 q11EdgeS001G017082E2LogP0 q11EdgeS001G017082E2LogP1 q11EdgeS001G017082E2LogP0_exact hBridge19
theorem q11EdgeS001G017082E2LogP2_exact : (q11EdgeS001G017082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082E2LogP2 := by
  have hBridge1 : q11EdgeS001G017082E2LogP2 = N3.frac (56009289187966624600152820250860452124050001) (46051839534503081650783087639439764643529900625) := rfl
  have hBridge2 : q11EdgeS001G017082E2LogP1 = N3.frac (7483935407789582506249) (214596923404095152118025) := rfl
  have hBridge3 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt4 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge8 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge10 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge9.trans hBridge8
  have hInt11 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46051839534503081650783087639439764643529900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7483935407789582506249 : Int) * (7483935407789582506249 : Int) * (46051839534503081650783087639439764643529900625 : Int) = (56009289187966624600152820250860452124050001 : Int) * 214596923404095152118025 * 214596923404095152118025 := rfl
  have hBridge15 : (q11EdgeS001G017082E2LogP1 * (q11EdgeS001G017082E2LogY ^ 2)) = N3.frac (56009289187966624600152820250860452124050001) (46051839534503081650783087639439764643529900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46051839534503081650783087639439764643529900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46051839534503081650783087639439764643529900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56009289187966624600152820250860452124050001 : Int) * 46051839534503081650783087639439764643529900625 = (56009289187966624600152820250860452124050001 : Int) * 46051839534503081650783087639439764643529900625 := rfl
  have hBridge19 : (q11EdgeS001G017082E2LogP1 * (q11EdgeS001G017082E2LogY ^ 2)) = q11EdgeS001G017082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E2LogY ^ 2) 1 q11EdgeS001G017082E2LogP1 q11EdgeS001G017082E2LogP2 q11EdgeS001G017082E2LogP1_exact hBridge19
theorem q11EdgeS001G017082E2LogP3_exact : (q11EdgeS001G017082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082E2LogP3 := by
  have hBridge1 : q11EdgeS001G017082E2LogP3 = N3.frac (419169902518949655109620614590274761189286155409150082237770956249) (9882583081203438758285711533064435866868115339737096106656886521265625) := rfl
  have hBridge2 : q11EdgeS001G017082E2LogP2 = N3.frac (56009289187966624600152820250860452124050001) (46051839534503081650783087639439764643529900625) := rfl
  have hBridge3 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt4 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge8 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge10 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge9.trans hBridge8
  have hInt11 : (46051839534503081650783087639439764643529900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9882583081203438758285711533064435866868115339737096106656886521265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56009289187966624600152820250860452124050001 : Int) * (7483935407789582506249 : Int) * (9882583081203438758285711533064435866868115339737096106656886521265625 : Int) = (419169902518949655109620614590274761189286155409150082237770956249 : Int) * 46051839534503081650783087639439764643529900625 * 214596923404095152118025 := rfl
  have hBridge15 : (q11EdgeS001G017082E2LogP2 * (q11EdgeS001G017082E2LogY ^ 2)) = N3.frac (419169902518949655109620614590274761189286155409150082237770956249) (9882583081203438758285711533064435866868115339737096106656886521265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9882583081203438758285711533064435866868115339737096106656886521265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9882583081203438758285711533064435866868115339737096106656886521265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (419169902518949655109620614590274761189286155409150082237770956249 : Int) * 9882583081203438758285711533064435866868115339737096106656886521265625 = (419169902518949655109620614590274761189286155409150082237770956249 : Int) * 9882583081203438758285711533064435866868115339737096106656886521265625 := rfl
  have hBridge19 : (q11EdgeS001G017082E2LogP2 * (q11EdgeS001G017082E2LogY ^ 2)) = q11EdgeS001G017082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E2LogY ^ 2) 2 q11EdgeS001G017082E2LogP2 q11EdgeS001G017082E2LogP3 q11EdgeS001G017082E2LogP2_exact hBridge19
theorem q11EdgeS001G017082E2LogP4_exact : (q11EdgeS001G017082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082E2LogP4 := by
  have hBridge1 : q11EdgeS001G017082E2LogP4 = N3.frac (3137040475341275034500389470765766496822712929722809390711410282188422658309306748100001) (2120771924511621008064978245972432418589232539822933328795550468454370729317637998422375390625) := rfl
  have hBridge2 : q11EdgeS001G017082E2LogP3 = N3.frac (419169902518949655109620614590274761189286155409150082237770956249) (9882583081203438758285711533064435866868115339737096106656886521265625) := rfl
  have hBridge3 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt4 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge8 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge10 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge9.trans hBridge8
  have hInt11 : (9882583081203438758285711533064435866868115339737096106656886521265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2120771924511621008064978245972432418589232539822933328795550468454370729317637998422375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (419169902518949655109620614590274761189286155409150082237770956249 : Int) * (7483935407789582506249 : Int) * (2120771924511621008064978245972432418589232539822933328795550468454370729317637998422375390625 : Int) = (3137040475341275034500389470765766496822712929722809390711410282188422658309306748100001 : Int) * 9882583081203438758285711533064435866868115339737096106656886521265625 * 214596923404095152118025 := rfl
  have hBridge15 : (q11EdgeS001G017082E2LogP3 * (q11EdgeS001G017082E2LogY ^ 2)) = N3.frac (3137040475341275034500389470765766496822712929722809390711410282188422658309306748100001) (2120771924511621008064978245972432418589232539822933328795550468454370729317637998422375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2120771924511621008064978245972432418589232539822933328795550468454370729317637998422375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2120771924511621008064978245972432418589232539822933328795550468454370729317637998422375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3137040475341275034500389470765766496822712929722809390711410282188422658309306748100001 : Int) * 2120771924511621008064978245972432418589232539822933328795550468454370729317637998422375390625 = (3137040475341275034500389470765766496822712929722809390711410282188422658309306748100001 : Int) * 2120771924511621008064978245972432418589232539822933328795550468454370729317637998422375390625 := rfl
  have hBridge19 : (q11EdgeS001G017082E2LogP3 * (q11EdgeS001G017082E2LogY ^ 2)) = q11EdgeS001G017082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E2LogY ^ 2) 3 q11EdgeS001G017082E2LogP3 q11EdgeS001G017082E2LogP4 q11EdgeS001G017082E2LogP3_exact hBridge19
theorem q11EdgeS001G017082E2LogP5_exact : (q11EdgeS001G017082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082E2LogP5 := by
  have hBridge1 : q11EdgeS001G017082E2LogP5 = N3.frac (23477408289075630919947129540889942748959698924342030465135213573353025769693726616729588847841933908459406249) (455111130241975799516062639058515819514489827457916342140760893719622174017665993056609501760227815314469605478515625) := rfl
  have hBridge2 : q11EdgeS001G017082E2LogP4 = N3.frac (3137040475341275034500389470765766496822712929722809390711410282188422658309306748100001) (2120771924511621008064978245972432418589232539822933328795550468454370729317637998422375390625) := rfl
  have hBridge3 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt4 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge8 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge10 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge9.trans hBridge8
  have hInt11 : (2120771924511621008064978245972432418589232539822933328795550468454370729317637998422375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (455111130241975799516062639058515819514489827457916342140760893719622174017665993056609501760227815314469605478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3137040475341275034500389470765766496822712929722809390711410282188422658309306748100001 : Int) * (7483935407789582506249 : Int) * (455111130241975799516062639058515819514489827457916342140760893719622174017665993056609501760227815314469605478515625 : Int) = (23477408289075630919947129540889942748959698924342030465135213573353025769693726616729588847841933908459406249 : Int) * 2120771924511621008064978245972432418589232539822933328795550468454370729317637998422375390625 * 214596923404095152118025 := rfl
  have hBridge15 : (q11EdgeS001G017082E2LogP4 * (q11EdgeS001G017082E2LogY ^ 2)) = N3.frac (23477408289075630919947129540889942748959698924342030465135213573353025769693726616729588847841933908459406249) (455111130241975799516062639058515819514489827457916342140760893719622174017665993056609501760227815314469605478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (455111130241975799516062639058515819514489827457916342140760893719622174017665993056609501760227815314469605478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (455111130241975799516062639058515819514489827457916342140760893719622174017665993056609501760227815314469605478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23477408289075630919947129540889942748959698924342030465135213573353025769693726616729588847841933908459406249 : Int) * 455111130241975799516062639058515819514489827457916342140760893719622174017665993056609501760227815314469605478515625 = (23477408289075630919947129540889942748959698924342030465135213573353025769693726616729588847841933908459406249 : Int) * 455111130241975799516062639058515819514489827457916342140760893719622174017665993056609501760227815314469605478515625 := rfl
  have hBridge19 : (q11EdgeS001G017082E2LogP4 * (q11EdgeS001G017082E2LogY ^ 2)) = q11EdgeS001G017082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E2LogY ^ 2) 4 q11EdgeS001G017082E2LogP4 q11EdgeS001G017082E2LogP5 q11EdgeS001G017082E2LogP4_exact hBridge19
theorem q11EdgeS001G017082E2LogP6_exact : (q11EdgeS001G017082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082E2LogP6 := by
  have hBridge1 : q11EdgeS001G017082E2LogP6 = N3.frac (175703407177745756419775689088364668858611748917544859690476553752074674416306273262403143454086572931267601739528552471563872150001) (97665448356888453422349430049791164124388250843263421642080660437336298291211542025185361128184562994447317742092806660132954405351806640625) := rfl
  have hBridge2 : q11EdgeS001G017082E2LogP5 = N3.frac (23477408289075630919947129540889942748959698924342030465135213573353025769693726616729588847841933908459406249) (455111130241975799516062639058515819514489827457916342140760893719622174017665993056609501760227815314469605478515625) := rfl
  have hBridge3 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hInt4 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge8 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge10 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge9.trans hBridge8
  have hInt11 : (455111130241975799516062639058515819514489827457916342140760893719622174017665993056609501760227815314469605478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97665448356888453422349430049791164124388250843263421642080660437336298291211542025185361128184562994447317742092806660132954405351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23477408289075630919947129540889942748959698924342030465135213573353025769693726616729588847841933908459406249 : Int) * (7483935407789582506249 : Int) * (97665448356888453422349430049791164124388250843263421642080660437336298291211542025185361128184562994447317742092806660132954405351806640625 : Int) = (175703407177745756419775689088364668858611748917544859690476553752074674416306273262403143454086572931267601739528552471563872150001 : Int) * 455111130241975799516062639058515819514489827457916342140760893719622174017665993056609501760227815314469605478515625 * 214596923404095152118025 := rfl
  have hBridge15 : (q11EdgeS001G017082E2LogP5 * (q11EdgeS001G017082E2LogY ^ 2)) = N3.frac (175703407177745756419775689088364668858611748917544859690476553752074674416306273262403143454086572931267601739528552471563872150001) (97665448356888453422349430049791164124388250843263421642080660437336298291211542025185361128184562994447317742092806660132954405351806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97665448356888453422349430049791164124388250843263421642080660437336298291211542025185361128184562994447317742092806660132954405351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97665448356888453422349430049791164124388250843263421642080660437336298291211542025185361128184562994447317742092806660132954405351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175703407177745756419775689088364668858611748917544859690476553752074674416306273262403143454086572931267601739528552471563872150001 : Int) * 97665448356888453422349430049791164124388250843263421642080660437336298291211542025185361128184562994447317742092806660132954405351806640625 = (175703407177745756419775689088364668858611748917544859690476553752074674416306273262403143454086572931267601739528552471563872150001 : Int) * 97665448356888453422349430049791164124388250843263421642080660437336298291211542025185361128184562994447317742092806660132954405351806640625 := rfl
  have hBridge19 : (q11EdgeS001G017082E2LogP5 * (q11EdgeS001G017082E2LogY ^ 2)) = q11EdgeS001G017082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E2LogY ^ 2) 5 q11EdgeS001G017082E2LogP5 q11EdgeS001G017082E2LogP6 q11EdgeS001G017082E2LogP5_exact hBridge19
def q11EdgeS001G017082E2LogPositive : QI := ⟨((-969891858107 : Rat) / 549755813888), ((-242472964335 : Rat) / 137438953472)⟩
theorem q11EdgeS001G017082E2LogPositive_exact : logPos q11EdgeS001G017082E2LogArgument q11EdgeS001G017082E2LogK = q11EdgeS001G017082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082E2LogArgument q11EdgeS001G017082E2LogK q11EdgeS001G017082E2LogDown q11EdgeS001G017082E2LogUp q11EdgeS001G017082E2LogY q11EdgeS001G017082E2LogH0 q11EdgeS001G017082E2LogP6 q11EdgeS001G017082E2LogPositive
    q11EdgeS001G017082E2LogDown_exact q11EdgeS001G017082E2LogUp_exact q11EdgeS001G017082E2LogY_exact q11EdgeS001G017082E2LogH0_exact q11EdgeS001G017082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082E2LogDown = N3.frac (188368165251) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G017082E2LogUp = N3.frac (753472661005) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082E2LogY = N3.frac (-86509741693) (463246072195) := rfl
  have hBridge7 : q11EdgeS001G017082E2LogH0 = N3.frac (319137062347124633057855918580216584938137349745587318415831773610858919016950607562884931606529437424227608552108091612) (315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125) := rfl
  have hBridge8 : q11EdgeS001G017082E2LogP6 = N3.frac (175703407177745756419775689088364668858611748917544859690476553752074674416306273262403143454086572931267601739528552471563872150001) (97665448356888453422349430049791164124388250843263421642080660437336298291211542025185361128184562994447317742092806660132954405351806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (188368165251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188368165250 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (463246072195 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463246072194 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-86509741693 : Int) * 1 < (0 : Int) * 463246072195 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86509741692 rfl
  have hBridge16 : q11EdgeS001G017082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G017082E2LogY) = N3.frac (86509741693) (463246072195) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-86509741693) (463246072195))
  have hInt18 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-86509741693 : Int) * (319137062347124633057855918580216584938137349745587318415831773610858919016950607562884931606529437424227608552108091612 : Int) * (146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375 : Int) = (-27608464828312588307112524240785776062992856511046358182730148696817458984021602548804587687162833143770537675881988735969299979116 : Int) * 463246072195 * 315392013257689229064631408867551462923541450428336025103547299347698166594242533188230384719837876012927436596611328125 := rfl
  have hBridge22 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogH0) = N3.frac (-27608464828312588307112524240785776062992856511046358182730148696817458984021602548804587687162833143770537675881988735969299979116) (146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-27608464828312588307112524240785776062992856511046358182730148696817458984021602548804587687162833143770537675881988735969299979116 : Int) * (146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375 : Int) = (-55216929656625176614225048481571552125985713022092716365460297393634917968043205097609175374325666287541075351763977471938599958232 : Int) * 1 * 146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogH0)) = N3.frac (-55216929656625176614225048481571552125985713022092716365460297393634917968043205097609175374325666287541075351763977471938599958232) (146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (97665448356888453422349430049791164124388250843263421642080660437336298291211542025185361128184562994447317742092806660132954405351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45243135340492192619651578899362660060639453610348176651410023074967571111704637131016294309444132718210267538877628704470127424760246313416649169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86509741693 : Int) * (175703407177745756419775689088364668858611748917544859690476553752074674416306273262403143454086572931267601739528552471563872150001 : Int) * (45243135340492192619651578899362660060639453610348176651410023074967571111704637131016294309444132718210267538877628704470127424760246313416649169921875 : Int) = (15200056369526787525901691340035506154745983537431778167563054597164810046601731247105968348644253229543566069546212541913187307447463059691693 : Int) * 463246072195 * 97665448356888453422349430049791164124388250843263421642080660437336298291211542025185361128184562994447317742092806660132954405351806640625 := rfl
  have hBridge32 : ((-q11EdgeS001G017082E2LogY) * q11EdgeS001G017082E2LogP6) = N3.frac (15200056369526787525901691340035506154745983537431778167563054597164810046601731247105968348644253229543566069546212541913187307447463059691693) (45243135340492192619651578899362660060639453610348176651410023074967571111704637131016294309444132718210267538877628704470127424760246313416649169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (463246072195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-86509741693 : Int) * (-86509741693 : Int) * (214596923404095152118025 : Int) = (7483935407789582506249 : Int) * 463246072195 * 463246072195 := rfl
  have hBridge37 : (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) = N3.frac (7483935407789582506249) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G017082E2LogY ^ 2) = (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogY) := pow_two q11EdgeS001G017082E2LogY
  have hBridge39 : (q11EdgeS001G017082E2LogY ^ 2) = N3.frac (7483935407789582506249) (214596923404095152118025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 214596923404095152118025 - (7483935407789582506249 : Int) * 1) * (214596923404095152118025 : Int) = (207112987996305569611776 : Int) * 1 * 214596923404095152118025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G017082E2LogY ^ 2)) = N3.frac (207112987996305569611776) (214596923404095152118025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (45243135340492192619651578899362660060639453610348176651410023074967571111704637131016294309444132718210267538877628704470127424760246313416649169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (214596923404095152118025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (43665308887237158349183282719203938120512873487712180775279050592399717048263587060468079252951906644618519413495951859927461275178795584716800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (207112987996305569611776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15200056369526787525901691340035506154745983537431778167563054597164810046601731247105968348644253229543566069546212541913187307447463059691693 : Int) * 214596923404095152118025 * (43665308887237158349183282719203938120512873487712180775279050592399717048263587060468079252951906644618519413495951859927461275178795584716800000000000 : Int) = (15200056369526787525901691340035506154745983537431778167563054597164810046601731247105968348644253229543566069546212541913187307447463059691693 : Int) * 45243135340492192619651578899362660060639453610348176651410023074967571111704637131016294309444132718210267538877628704470127424760246313416649169921875 * (207112987996305569611776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G017082E2LogY) * q11EdgeS001G017082E2LogP6) / ((1 : Rat) - (q11EdgeS001G017082E2LogY ^ 2))) = N3.frac (15200056369526787525901691340035506154745983537431778167563054597164810046601731247105968348644253229543566069546212541913187307447463059691693) (43665308887237158349183282719203938120512873487712180775279050592399717048263587060468079252951906644618519413495951859927461275178795584716800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (43665308887237158349183282719203938120512873487712180775279050592399717048263587060468079252951906644618519413495951859927461275178795584716800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (21832654443618579174591641359601969060256436743856090387639525296199858524131793530234039626475953322309259706747975929963730637589397792358400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15200056369526787525901691340035506154745983537431778167563054597164810046601731247105968348644253229543566069546212541913187307447463059691693 : Int) * (21832654443618579174591641359601969060256436743856090387639525296199858524131793530234039626475953322309259706747975929963730637589397792358400000000000 : Int) = (15200056369526787525901691340035506154745983537431778167563054597164810046601731247105968348644253229543566069546212541913187307447463059691693 : Int) * 1 * 43665308887237158349183282719203938120512873487712180775279050592399717048263587060468079252951906644618519413495951859927461275178795584716800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G017082E2LogY) * q11EdgeS001G017082E2LogP6) / ((1 : Rat) - (q11EdgeS001G017082E2LogY ^ 2)))) = N3.frac (15200056369526787525901691340035506154745983537431778167563054597164810046601731247105968348644253229543566069546212541913187307447463059691693) (21832654443618579174591641359601969060256436743856090387639525296199858524131793530234039626475953322309259706747975929963730637589397792358400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G017082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G017082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G017082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G017082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753472661005 : Int) * 274877906944 - (188368165251 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G017082E2LogUp - q11EdgeS001G017082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753472661004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (188368165251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (753472661004 : Int) = (1 : Int) * 1099511627776 * (188368165251 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G017082E2LogUp - q11EdgeS001G017082E2LogDown) / q11EdgeS001G017082E2LogDown) = N3.frac (1) (753472661004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21832654443618579174591641359601969060256436743856090387639525296199858524131793530234039626475953322309259706747975929963730637589397792358400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (48031839775960874184101610991124331932564160836483398852806955651639688753089945766514887178247097309080371354845547045920207402696675143188480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-55216929656625176614225048481571552125985713022092716365460297393634917968043205097609175374325666287541075351763977471938599958232 : Int) * 21832654443618579174591641359601969060256436743856090387639525296199858524131793530234039626475953322309259706747975929963730637589397792358400000000000 - (15200056369526787525901691340035506154745983537431778167563054597164810046601731247105968348644253229543566069546212541913187307447463059691693 : Int) * 146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375) * (48031839775960874184101610991124331932564160836483398852806955651639688753089945766514887178247097309080371354845547045920207402696675143188480000000000 : Int) = (-18152608428940852936343075485889440130408233950418454019124665527612323029210029047805503531820815618304825068507116148480597371941126687981907496488931 : Int) * 146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375 * 21832654443618579174591641359601969060256436743856090387639525296199858524131793530234039626475953322309259706747975929963730637589397792358400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082E2LogY) * q11EdgeS001G017082E2LogP6) / ((1 : Rat) - (q11EdgeS001G017082E2LogY ^ 2))))) = N3.frac (-18152608428940852936343075485889440130408233950418454019124665527612323029210029047805503531820815618304825068507116148480597371941126687981907496488931) (48031839775960874184101610991124331932564160836483398852806955651639688753089945766514887178247097309080371354845547045920207402696675143188480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G017082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (48031839775960874184101610991124331932564160836483398852806955651639688753089945766514887178247097309080371354845547045920207402696675143188480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2345304676560589559770586474175992770144734415843915959609714631427719177396970008130609725500346548294940007560817726851572627084798590976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18152608428940852936343075485889440130408233950418454019124665527612323029210029047805503531820815618304825068507116148480597371941126687981907496488931 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 48031839775960874184101610991124331932564160836483398852806955651639688753089945766514887178247097309080371354845547045920207402696675143188480000000000) * (2345304676560589559770586474175992770144734415843915959609714631427719177396970008130609725500346548294940007560817726851572627084798590976000000000000000000000 : Int) = (-4137640481668431795359627121892392640275615129274639940519816760916071403326857036739614113998687337563866421270594928124663541639858838233385621033532069208311 : Int) * 48031839775960874184101610991124331932564160836483398852806955651639688753089945766514887178247097309080371354845547045920207402696675143188480000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082E2LogY) * q11EdgeS001G017082E2LogP6) / ((1 : Rat) - (q11EdgeS001G017082E2LogY ^ 2))))) + ((q11EdgeS001G017082E2LogK : Rat) * L2.hi)) = N3.frac (-4137640481668431795359627121892392640275615129274639940519816760916071403326857036739614113998687337563866421270594928124663541639858838233385621033532069208311) (2345304676560589559770586474175992770144734415843915959609714631427719177396970008130609725500346548294940007560817726851572627084798590976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21832654443618579174591641359601969060256436743856090387639525296199858524131793530234039626475953322309259706747975929963730637589397792358400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (240159198879804370920508054955621659662820804182416994264034778258198443765449728832574435891235486545401856774227735229601037013483375715942400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-55216929656625176614225048481571552125985713022092716365460297393634917968043205097609175374325666287541075351763977471938599958232 : Int) * 21832654443618579174591641359601969060256436743856090387639525296199858524131793530234039626475953322309259706747975929963730637589397792358400000000000 + (15200056369526787525901691340035506154745983537431778167563054597164810046601731247105968348644253229543566069546212541913187307447463059691693 : Int) * 146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375) * (240159198879804370920508054955621659662820804182416994264034778258198443765449728832574435891235486545401856774227735229601037013483375715942400000000000 : Int) = (-90763041810303024552126051859609991171260034347680632272124207951674414008424324213789430222772774421350554292577127212386310937615512676065350169227409 : Int) * 146104111343297901746148133953322308186356748510199963958837204584221061289185613800654656324218641560180042046930096400948583984375 * 21832654443618579174591641359601969060256436743856090387639525296199858524131793530234039626475953322309259706747975929963730637589397792358400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082E2LogY) * q11EdgeS001G017082E2LogP6) / ((1 : Rat) - (q11EdgeS001G017082E2LogY ^ 2))))) = N3.frac (-90763041810303024552126051859609991171260034347680632272124207951674414008424324213789430222772774421350554292577127212386310937615512676065350169227409) (240159198879804370920508054955621659662820804182416994264034778258198443765449728832574435891235486545401856774227735229601037013483375715942400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (240159198879804370920508054955621659662820804182416994264034778258198443765449728832574435891235486545401856774227735229601037013483375715942400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753472661004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (80053066293268123640169351651873886554273601394138998088011592752732814588483242944191478630411828848467285591409245076533679004494458571980800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-90763041810303024552126051859609991171260034347680632272124207951674414008424324213789430222772774421350554292577127212386310937615512676065350169227409 : Int) * 753472661004 + (1 : Int) * 240159198879804370920508054955621659662820804182416994264034778258198443765449728832574435891235486545401856774227735229601037013483375715942400000000000) * (80053066293268123640169351651873886554273601394138998088011592752732814588483242944191478630411828848467285591409245076533679004494458571980800000000000 : Int) = (-30254347269994762701708792801155054829903449078144103191958404882494885603421476835560038423929972762705822666710129016367759576243866939159916723075803 : Int) * 240159198879804370920508054955621659662820804182416994264034778258198443765449728832574435891235486545401856774227735229601037013483375715942400000000000 * 753472661004 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082E2LogY) * q11EdgeS001G017082E2LogP6) / ((1 : Rat) - (q11EdgeS001G017082E2LogY ^ 2))))) + ((q11EdgeS001G017082E2LogUp - q11EdgeS001G017082E2LogDown) / q11EdgeS001G017082E2LogDown)) = N3.frac (-30254347269994762701708792801155054829903449078144103191958404882494885603421476835560038423929972762705822666710129016367759576243866939159916723075803) (80053066293268123640169351651873886554273601394138998088011592752732814588483242944191478630411828848467285591409245076533679004494458571980800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G017082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (80053066293268123640169351651873886554273601394138998088011592752732814588483242944191478630411828848467285591409245076533679004494458571980800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (781768225520196519923528824725330923381578138614638653203238210475906392465656669376869908500115516098313335853605908950524209028266196992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-30254347269994762701708792801155054829903449078144103191958404882494885603421476835560038423929972762705822666710129016367759576243866939159916723075803 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 80053066293268123640169351651873886554273601394138998088011592752732814588483242944191478630411828848467285591409245076533679004494458571980800000000000) * (781768225520196519923528824725330923381578138614638653203238210475906392465656669376869908500115516098313335853605908950524209028266196992000000000000000000000 : Int) = (-1379213492799894008033061522975388546419437339225754967676287375386926820886576745681226191401759518572487354570056171788981233136064638483755528016241768019203 : Int) * 80053066293268123640169351651873886554273601394138998088011592752732814588483242944191478630411828848467285591409245076533679004494458571980800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082E2LogY) * q11EdgeS001G017082E2LogP6) / ((1 : Rat) - (q11EdgeS001G017082E2LogY ^ 2))))) + ((q11EdgeS001G017082E2LogUp - q11EdgeS001G017082E2LogDown) / q11EdgeS001G017082E2LogDown)) + ((q11EdgeS001G017082E2LogK : Rat) * L2.lo)) = N3.frac (-1379213492799894008033061522975388546419437339225754967676287375386926820886576745681226191401759518572487354570056171788981233136064638483755528016241768019203) (781768225520196519923528824725330923381578138614638653203238210475906392465656669376869908500115516098313335853605908950524209028266196992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2345304676560589559770586474175992770144734415843915959609714631427719177396970008130609725500346548294940007560817726851572627084798590976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1939783716214 : Int) * 2345304676560589559770586474175992770144734415843915959609714631427719177396970008130609725500346548294940007560817726851572627084798590976000000000000000000000 ≤ (-4137640481668431795359627121892392640275615129274639940519816760916071403326857036739614113998687337563866421270594928124663541639858838233385621033532069208311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1643584557460764063048201713385227741321709956788626426832936870132391231482978071951925144279993987048688222552990835907052522286156914772491106072484762353664 rfl
  have hInt115 : (-4137640481668431795359627121892392640275615129274639940519816760916071403326857036739614113998687337563866421270594928124663541639858838233385621033532069208311 : Int) * 1099511627776 < ((-1939783716214 : Int)+1) * 2345304676560589559770586474175992770144734415843915959609714631427719177396970008130609725500346548294940007560817726851572627084798590976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701720119099825496722384760790765028823024459055289532776777761295327945913991936178684581220352561246251785007826890944520104798641676203508893927515237646335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082E2LogY) * q11EdgeS001G017082E2LogP6) / ((1 : Rat) - (q11EdgeS001G017082E2LogY ^ 2))))) + ((q11EdgeS001G017082E2LogK : Rat) * L2.hi))) = N3.frac (-1939783716214) 1099511627776 := root129_rdn_cert (-1939783716214 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (781768225520196519923528824725330923381578138614638653203238210475906392465656669376869908500115516098313335853605908950524209028266196992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1939783714680 : Int)-1) * 781768225520196519923528824725330923381578138614638653203238210475906392465656669376869908500115516098313335853605908950524209028266196992000000000000000000000 < (-1379213492799894008033061522975388546419437339225754967676287375386926820886576745681226191401759518572487354570056171788981233136064638483755528016241768019203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106632393691274528257494614415354427821153822831339227033964164272571729533180939049109478654023148289878001241470804919340980019655296775641479245930243817471 rfl
  have hInt119 : (-1379213492799894008033061522975388546419437339225754967676287375386926820886576745681226191401759518572487354570056171788981233136064638483755528016241768019203 : Int) * 1099511627776 ≤ (-1939783714680 : Int) * 781768225520196519923528824725330923381578138614638653203238210475906392465656669376869908500115516098313335853605908950524209028266196992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 675135831828921991666034210309976495560424315783299426169274046203334662932475730327760429846092367808435334612135104031183229008610900216358520754069756182528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082E2LogY) * q11EdgeS001G017082E2LogP6) / ((1 : Rat) - (q11EdgeS001G017082E2LogY ^ 2))))) + ((q11EdgeS001G017082E2LogUp - q11EdgeS001G017082E2LogDown) / q11EdgeS001G017082E2LogDown)) + ((q11EdgeS001G017082E2LogK : Rat) * L2.lo))) = N3.frac (-1939783714680) 1099511627776 := root129_rup_cert (-1939783714680 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G017082E2LogPositive.lo = N3.frac (-969891858107) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G017082E2LogPositive.hi = N3.frac (-242472964335) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1939783716214 : Int) * 549755813888 = (-969891858107 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082E2LogY) * q11EdgeS001G017082E2LogP6) / ((1 : Rat) - (q11EdgeS001G017082E2LogY ^ 2))))) + ((q11EdgeS001G017082E2LogK : Rat) * L2.hi))) = q11EdgeS001G017082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1939783714680 : Int) * 137438953472 = (-242472964335 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G017082E2LogY * q11EdgeS001G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082E2LogY) * q11EdgeS001G017082E2LogP6) / ((1 : Rat) - (q11EdgeS001G017082E2LogY ^ 2))))) + ((q11EdgeS001G017082E2LogUp - q11EdgeS001G017082E2LogDown) / q11EdgeS001G017082E2LogDown)) + ((q11EdgeS001G017082E2LogK : Rat) * L2.lo))) = q11EdgeS001G017082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G017082E2LogValue : QI := ⟨((-969891858107 : Rat) / 549755813888), ((-242472964335 : Rat) / 137438953472)⟩
theorem q11EdgeS001G017082E2LogValue_exact : logI q11EdgeS001G017082E2LogArgument = q11EdgeS001G017082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082E2LogArgument q11EdgeS001G017082E2LogK q11EdgeS001G017082E2LogPositive q11EdgeS001G017082E2LogValue q11EdgeS001G017082E2LogK_exact q11EdgeS001G017082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082E2LogArgument = N3.frac (268730923585021524432444332525452718763521) (1568591884041326121709456102087488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt7 : (0 : Int) * 1568591884041326121709456102087488025000000 < (268730923585021524432444332525452718763521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268730923585021524432444332525452718763520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082E2LogPositive.lo = N3.frac (-969891858107) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G017082E2LogPositive.hi = N3.frac (-242472964335) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G017082E2LogValue.lo = N3.frac (-969891858107) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G017082E2LogValue.hi = N3.frac (-242472964335) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-969891858107 : Int) * 549755813888 = (-969891858107 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G017082E2LogPositive.lo = q11EdgeS001G017082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-242472964335 : Int) * 137438953472 = (-242472964335 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G017082E2LogPositive.hi = q11EdgeS001G017082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082E2AtanMagnitude : Rat := ((502765589398078060289 : Rat) / 126323733725000000000)
def q11EdgeS001G017082E2AtanReduced : Rat := ((126323733725000000000 : Rat) / 502765589398078060289)
def q11EdgeS001G017082E2AtanRatio : Rat := ((148785029524819983 : Rat) / 125728593606900720068)
def q11EdgeS001G017082E2AtanDown : Rat := ((325285731 : Rat) / 274877906944)
def q11EdgeS001G017082E2AtanUp : Rat := ((1301142925 : Rat) / 1099511627776)
def q11EdgeS001G017082E2AtanIndex : Nat := 1
theorem q11EdgeS001G017082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082E2AtanArgument = q11EdgeS001G017082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082E2AtanArgument = N3.frac (502765589398078060289) (126323733725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (0 : Int) * 126323733725000000000 ≤ (502765589398078060289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 502765589398078060289 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082E2AtanMagnitude = N3.frac (502765589398078060289) (126323733725000000000) := rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (502765589398078060289 : Int) * 126323733725000000000 = (502765589398078060289 : Int) * 126323733725000000000 := rfl
  have hBridge11 : q11EdgeS001G017082E2AtanArgument = q11EdgeS001G017082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082E2AtanMagnitude = q11EdgeS001G017082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G017082E2AtanMagnitude = N3.frac (502765589398078060289) (126323733725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (1 : Int) * 126323733725000000000 < (502765589398078060289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376441855673078060288 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (502765589398078060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (502765589398078060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 126323733725000000000 * (502765589398078060289 : Int) = (126323733725000000000 : Int) * 1 * (502765589398078060289 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082E2AtanMagnitude) = N3.frac (126323733725000000000) (502765589398078060289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082E2AtanReduced = N3.frac (126323733725000000000) (502765589398078060289) := rfl
  have hInt14 : (502765589398078060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (502765589398078060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (126323733725000000000 : Int) * 502765589398078060289 = (126323733725000000000 : Int) * 502765589398078060289 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082E2AtanMagnitude) = q11EdgeS001G017082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082E2AtanIndex_exact : atIdx q11EdgeS001G017082E2AtanReduced = q11EdgeS001G017082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G017082E2AtanReduced = N3.frac (126323733725000000000) (502765589398078060289) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (502765589398078060289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502765589398078060288 rfl
  have hInt12 : (1 : Int) * 502765589398078060289 ≤ (126323733725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507824280401921939711 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G017082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (502765589398078060289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502765589398078060288 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (126323733725000000000 : Int) * 8 < (3 : Int) * 502765589398078060289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497706898394234180866 rfl
  have hBridge25 : q11EdgeS001G017082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G017082E2AtanIndex]
theorem q11EdgeS001G017082E2AtanRatio_exact : (q11EdgeS001G017082E2AtanReduced - (q11EdgeS001G017082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082E2AtanReduced * ((q11EdgeS001G017082E2AtanIndex : Rat) / 4)) = q11EdgeS001G017082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G017082E2AtanReduced = N3.frac (126323733725000000000) (502765589398078060289) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G017082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G017082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G017082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (502765589398078060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2011062357592312241156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((126323733725000000000 : Int) * 4 - (1 : Int) * 502765589398078060289) * (2011062357592312241156 : Int) = (2529345501921939711 : Int) * 502765589398078060289 * 4 := rfl
  have hBridge16 : (q11EdgeS001G017082E2AtanReduced - ((q11EdgeS001G017082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2529345501921939711) (2011062357592312241156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (502765589398078060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502765589398078060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126323733725000000000 : Int) * (1 : Int) * (502765589398078060289 : Int) = (31580933431250000000 : Int) * 502765589398078060289 * 4 := rfl
  have hBridge22 : (q11EdgeS001G017082E2AtanReduced * ((q11EdgeS001G017082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (31580933431250000000) (502765589398078060289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (502765589398078060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (502765589398078060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 502765589398078060289 + (31580933431250000000 : Int) * 1) * (502765589398078060289 : Int) = (534346522829328060289 : Int) * 1 * 502765589398078060289 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082E2AtanReduced * ((q11EdgeS001G017082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (534346522829328060289) (502765589398078060289) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2011062357592312241156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (502765589398078060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125728593606900720068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (534346522829328060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2529345501921939711 : Int) * 502765589398078060289 * (125728593606900720068 : Int) = (148785029524819983 : Int) * 2011062357592312241156 * (534346522829328060289 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082E2AtanReduced - ((q11EdgeS001G017082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082E2AtanReduced * ((q11EdgeS001G017082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (148785029524819983) (125728593606900720068) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082E2AtanRatio = N3.frac (148785029524819983) (125728593606900720068) := rfl
  have hInt35 : (125728593606900720068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (125728593606900720068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (148785029524819983 : Int) * 125728593606900720068 = (148785029524819983 : Int) * 125728593606900720068 := rfl
  have hBridge38 : ((q11EdgeS001G017082E2AtanReduced - ((q11EdgeS001G017082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082E2AtanReduced * ((q11EdgeS001G017082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082E2AtanDown_exact : rdn q11EdgeS001G017082E2AtanRatio = q11EdgeS001G017082E2AtanDown := by
  have hBridge1 : q11EdgeS001G017082E2AtanRatio = N3.frac (148785029524819983) (125728593606900720068) := rfl
  have hInt2 : 0 < (125728593606900720068 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1301142924 : Int) * 125728593606900720068 ≤ (148785029524819983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85444529814719648976 rfl
  have hInt4 : (148785029524819983 : Int) * 1099511627776 < ((1301142924 : Int)+1) * 125728593606900720068 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40284063792181071091 rfl
  have hBridge5 : (rdn q11EdgeS001G017082E2AtanRatio) = N3.frac (1301142924) 1099511627776 := root129_rdn_cert (1301142924 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1301142924 : Int) * 274877906944 = (325285731 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082E2AtanRatio) = q11EdgeS001G017082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082E2AtanUp_exact : rup q11EdgeS001G017082E2AtanRatio = q11EdgeS001G017082E2AtanUp := by
  have hBridge1 : q11EdgeS001G017082E2AtanRatio = N3.frac (148785029524819983) (125728593606900720068) := rfl
  have hInt2 : 0 < (125728593606900720068 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1301142925 : Int)-1) * 125728593606900720068 < (148785029524819983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85444529814719648975 rfl
  have hInt4 : (148785029524819983 : Int) * 1099511627776 ≤ (1301142925 : Int) * 125728593606900720068 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40284063792181071092 rfl
  have hBridge5 : (rup q11EdgeS001G017082E2AtanRatio) = N3.frac (1301142925) 1099511627776 := root129_rup_cert (1301142925 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082E2AtanUp = N3.frac (1301142925) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1301142925 : Int) * 1099511627776 = (1301142925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082E2AtanRatio) = q11EdgeS001G017082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082E2AtanH0 : Rat := ((948110331524784710013542135171194516923359837424369129455951864610553505850257689765695381355031601202031769059623717 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G017082E2AtanH1 : Rat := ((12548131070822876163482141685011666253446583472637567416907137513133485741434312500233942574089 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G017082E2AtanH2 : Rat := ((33214621069955206975780863631278409046101868667666325943216424063766037 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G017082E2AtanH3 : Rat := ((62798830078855487837640085658432920467764556215 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G017082E2AtanH4 : Rat := ((831135548687796427771247 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G017082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082E2AtanP1 : Rat := ((105810806792204361 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G017082E2AtanP2 : Rat := ((11195926834017200535837681587418321 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G017082E2AtanP3 : Rat := ((1184650051093850269905966387438240145858922627497881 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G017082E2AtanP4 : Rat := ((125348777672666415437488851764282097102879627221903148167485846459041 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G017082E2AtanP5 : Rat := ((13263255295961485904877302829009601962372779636455819304785089105334820167674688077801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G017082E2AtanP6 : Rat := ((1403395743556662055069741565327416636436889471259651159721964572096031978826546793293353642154659490161 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G017082E2AtanH6_exact : hsum (-q11EdgeS001G017082E2AtanDown ^ 2) 6 0 = q11EdgeS001G017082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (325285731 : Int) * (325285731 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2AtanDown ^ 2) = (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) := pow_two q11EdgeS001G017082E2AtanDown
  have hBridge8 : (q11EdgeS001G017082E2AtanDown ^ 2) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E2AtanDown ^ 2)) = N3.frac (-105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082E2AtanH5_exact : hsum (-q11EdgeS001G017082E2AtanDown ^ 2) 5 1 = q11EdgeS001G017082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (325285731 : Int) * (325285731 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2AtanDown ^ 2) = (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) := pow_two q11EdgeS001G017082E2AtanDown
  have hBridge8 : (q11EdgeS001G017082E2AtanDown ^ 2) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E2AtanDown ^ 2)) = N3.frac (-105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-105810806792204361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH6)) = q11EdgeS001G017082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082E2AtanDown ^ 2) 5 0 q11EdgeS001G017082E2AtanH6 q11EdgeS001G017082E2AtanH5 q11EdgeS001G017082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cfeef579292778dd : q11EdgeS001G017082E2AtanH4 = N3.frac (831135548687796427771247) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanH4_exact : hsum (-q11EdgeS001G017082E2AtanDown ^ 2) 4 2 = q11EdgeS001G017082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (325285731 : Int) * (325285731 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2AtanDown ^ 2) = (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) := pow_two q11EdgeS001G017082E2AtanDown
  have hBridge8 : (q11EdgeS001G017082E2AtanDown ^ 2) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E2AtanDown ^ 2)) = N3.frac (-105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E2AtanH4 = N3.frac (831135548687796427771247) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cfeef579292778dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-105810806792204361 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-105810806792204361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH5) = N3.frac (-105810806792204361) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-105810806792204361 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831135548687796427771247 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH5)) = N3.frac (831135548687796427771247) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831135548687796427771247 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831135548687796427771247 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH5)) = q11EdgeS001G017082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082E2AtanDown ^ 2) 4 1 q11EdgeS001G017082E2AtanH5 q11EdgeS001G017082E2AtanH4 q11EdgeS001G017082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a3dd019079fd031b : q11EdgeS001G017082E2AtanH3 = N3.frac (62798830078855487837640085658432920467764556215) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanH3_exact : hsum (-q11EdgeS001G017082E2AtanDown ^ 2) 3 3 = q11EdgeS001G017082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (325285731 : Int) * (325285731 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2AtanDown ^ 2) = (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) := pow_two q11EdgeS001G017082E2AtanDown
  have hBridge8 : (q11EdgeS001G017082E2AtanDown ^ 2) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E2AtanDown ^ 2)) = N3.frac (-105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E2AtanH3 = N3.frac (62798830078855487837640085658432920467764556215) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a3dd019079fd031b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082E2AtanH4 = N3.frac (831135548687796427771247) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cfeef579292778dd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-105810806792204361 : Int) * (831135548687796427771247 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-9771458106704132070999620695076153756463 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH4) = N3.frac (-9771458106704132070999620695076153756463) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-9771458106704132070999620695076153756463 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62798830078855487837640085658432920467764556215 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH4)) = N3.frac (62798830078855487837640085658432920467764556215) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62798830078855487837640085658432920467764556215 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62798830078855487837640085658432920467764556215 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH4)) = q11EdgeS001G017082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082E2AtanDown ^ 2) 3 2 q11EdgeS001G017082E2AtanH4 q11EdgeS001G017082E2AtanH3 q11EdgeS001G017082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d2ac85857fb29d5d : q11EdgeS001G017082E2AtanH2 = N3.frac (33214621069955206975780863631278409046101868667666325943216424063766037) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanH2_exact : hsum (-q11EdgeS001G017082E2AtanDown ^ 2) 2 4 = q11EdgeS001G017082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (325285731 : Int) * (325285731 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2AtanDown ^ 2) = (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) := pow_two q11EdgeS001G017082E2AtanDown
  have hBridge8 : (q11EdgeS001G017082E2AtanDown ^ 2) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E2AtanDown ^ 2)) = N3.frac (-105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E2AtanH2 = N3.frac (33214621069955206975780863631278409046101868667666325943216424063766037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d2ac85857fb29d5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082E2AtanH3 = N3.frac (62798830078855487837640085658432920467764556215) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a3dd019079fd031b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-105810806792204361 : Int) * (62798830078855487837640085658432920467764556215 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-6644794876250249779791185955188763818652180731870700644752653615 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH3) = N3.frac (-6644794876250249779791185955188763818652180731870700644752653615) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-6644794876250249779791185955188763818652180731870700644752653615 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33214621069955206975780863631278409046101868667666325943216424063766037 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH3)) = N3.frac (33214621069955206975780863631278409046101868667666325943216424063766037) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33214621069955206975780863631278409046101868667666325943216424063766037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33214621069955206975780863631278409046101868667666325943216424063766037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH3)) = q11EdgeS001G017082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082E2AtanDown ^ 2) 2 3 q11EdgeS001G017082E2AtanH3 q11EdgeS001G017082E2AtanH2 q11EdgeS001G017082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8d76068cf5ef54bc : q11EdgeS001G017082E2AtanH1 = N3.frac (12548131070822876163482141685011666253446583472637567416907137513133485741434312500233942574089) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanH1_exact : hsum (-q11EdgeS001G017082E2AtanDown ^ 2) 1 5 = q11EdgeS001G017082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (325285731 : Int) * (325285731 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2AtanDown ^ 2) = (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) := pow_two q11EdgeS001G017082E2AtanDown
  have hBridge8 : (q11EdgeS001G017082E2AtanDown ^ 2) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E2AtanDown ^ 2)) = N3.frac (-105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E2AtanH1 = N3.frac (12548131070822876163482141685011666253446583472637567416907137513133485741434312500233942574089) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8d76068cf5ef54bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082E2AtanH2 = N3.frac (33214621069955206975780863631278409046101868667666325943216424063766037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d2ac85857fb29d5d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-105810806792204361 : Int) * (33214621069955206975780863631278409046101868667666325943216424063766037 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-3514465852709310494585196701072876820610781533295670495884963167688369280536618595087357 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH2) = N3.frac (-3514465852709310494585196701072876820610781533295670495884963167688369280536618595087357) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-3514465852709310494585196701072876820610781533295670495884963167688369280536618595087357 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12548131070822876163482141685011666253446583472637567416907137513133485741434312500233942574089 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH2)) = N3.frac (12548131070822876163482141685011666253446583472637567416907137513133485741434312500233942574089) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12548131070822876163482141685011666253446583472637567416907137513133485741434312500233942574089 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12548131070822876163482141685011666253446583472637567416907137513133485741434312500233942574089 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH2)) = q11EdgeS001G017082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082E2AtanDown ^ 2) 1 4 q11EdgeS001G017082E2AtanH2 q11EdgeS001G017082E2AtanH1 q11EdgeS001G017082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_da73e192c37caeba : q11EdgeS001G017082E2AtanH0 = N3.frac (948110331524784710013542135171194516923359837424369129455951864610553505850257689765695381355031601202031769059623717) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanH0_exact : hsum (-q11EdgeS001G017082E2AtanDown ^ 2) 0 6 = q11EdgeS001G017082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (325285731 : Int) * (325285731 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082E2AtanDown ^ 2) = (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) := pow_two q11EdgeS001G017082E2AtanDown
  have hBridge8 : (q11EdgeS001G017082E2AtanDown ^ 2) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082E2AtanDown ^ 2)) = N3.frac (-105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082E2AtanH0 = N3.frac (948110331524784710013542135171194516923359837424369129455951864610553505850257689765695381355031601202031769059623717) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_da73e192c37caeba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082E2AtanH1 = N3.frac (12548131070822876163482141685011666253446583472637567416907137513133485741434312500233942574089) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8d76068cf5ef54bc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-105810806792204361 : Int) * (12548131070822876163482141685011666253446583472637567416907137513133485741434312500233942574089 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-442575957446031922267238511190261371388771205680991553945429109174276393940571460400403136681404877716957134043 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH1) = N3.frac (-442575957446031922267238511190261371388771205680991553945429109174276393940571460400403136681404877716957134043) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-442575957446031922267238511190261371388771205680991553945429109174276393940571460400403136681404877716957134043 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948110331524784710013542135171194516923359837424369129455951864610553505850257689765695381355031601202031769059623717 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH1)) = N3.frac (948110331524784710013542135171194516923359837424369129455951864610553505850257689765695381355031601202031769059623717) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948110331524784710013542135171194516923359837424369129455951864610553505850257689765695381355031601202031769059623717 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948110331524784710013542135171194516923359837424369129455951864610553505850257689765695381355031601202031769059623717 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082E2AtanDown ^ 2)) * q11EdgeS001G017082E2AtanH1)) = q11EdgeS001G017082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082E2AtanDown ^ 2) 0 5 q11EdgeS001G017082E2AtanH1 q11EdgeS001G017082E2AtanH0 q11EdgeS001G017082E2AtanH1_exact hBridge33
theorem q11EdgeS001G017082E2AtanP0_exact : (q11EdgeS001G017082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G017082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5bc715e68f206b70 : q11EdgeS001G017082E2AtanP1 = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanP1_exact : (q11EdgeS001G017082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G017082E2AtanP1 = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5bc715e68f206b70
  have hBridge2 : q11EdgeS001G017082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (325285731 : Int) * (325285731 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E2AtanDown ^ 2) = (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) := pow_two q11EdgeS001G017082E2AtanDown
  have hBridge10 : (q11EdgeS001G017082E2AtanDown ^ 2) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (105810806792204361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E2AtanP0 * (q11EdgeS001G017082E2AtanDown ^ 2)) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105810806792204361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (105810806792204361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082E2AtanP0 * (q11EdgeS001G017082E2AtanDown ^ 2)) = q11EdgeS001G017082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E2AtanDown ^ 2) 0 q11EdgeS001G017082E2AtanP0 q11EdgeS001G017082E2AtanP1 q11EdgeS001G017082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f35f49371049ec4a : q11EdgeS001G017082E2AtanP2 = N3.frac (11195926834017200535837681587418321) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanP2_exact : (q11EdgeS001G017082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G017082E2AtanP2 = N3.frac (11195926834017200535837681587418321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f35f49371049ec4a
  have hBridge2 : q11EdgeS001G017082E2AtanP1 = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5bc715e68f206b70
  have hBridge3 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (325285731 : Int) * (325285731 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E2AtanDown ^ 2) = (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) := pow_two q11EdgeS001G017082E2AtanDown
  have hBridge10 : (q11EdgeS001G017082E2AtanDown ^ 2) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105810806792204361 : Int) * (105810806792204361 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (11195926834017200535837681587418321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E2AtanP1 * (q11EdgeS001G017082E2AtanDown ^ 2)) = N3.frac (11195926834017200535837681587418321) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11195926834017200535837681587418321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (11195926834017200535837681587418321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082E2AtanP1 * (q11EdgeS001G017082E2AtanDown ^ 2)) = q11EdgeS001G017082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E2AtanDown ^ 2) 1 q11EdgeS001G017082E2AtanP1 q11EdgeS001G017082E2AtanP2 q11EdgeS001G017082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fbc6d17450610cf5 : q11EdgeS001G017082E2AtanP3 = N3.frac (1184650051093850269905966387438240145858922627497881) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanP3_exact : (q11EdgeS001G017082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G017082E2AtanP3 = N3.frac (1184650051093850269905966387438240145858922627497881) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fbc6d17450610cf5
  have hBridge2 : q11EdgeS001G017082E2AtanP2 = N3.frac (11195926834017200535837681587418321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f35f49371049ec4a
  have hBridge3 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (325285731 : Int) * (325285731 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E2AtanDown ^ 2) = (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) := pow_two q11EdgeS001G017082E2AtanDown
  have hBridge10 : (q11EdgeS001G017082E2AtanDown ^ 2) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11195926834017200535837681587418321 : Int) * (105810806792204361 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1184650051093850269905966387438240145858922627497881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E2AtanP2 * (q11EdgeS001G017082E2AtanDown ^ 2)) = N3.frac (1184650051093850269905966387438240145858922627497881) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1184650051093850269905966387438240145858922627497881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1184650051093850269905966387438240145858922627497881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082E2AtanP2 * (q11EdgeS001G017082E2AtanDown ^ 2)) = q11EdgeS001G017082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E2AtanDown ^ 2) 2 q11EdgeS001G017082E2AtanP2 q11EdgeS001G017082E2AtanP3 q11EdgeS001G017082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0f897d36a44fec12 : q11EdgeS001G017082E2AtanP4 = N3.frac (125348777672666415437488851764282097102879627221903148167485846459041) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanP4_exact : (q11EdgeS001G017082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G017082E2AtanP4 = N3.frac (125348777672666415437488851764282097102879627221903148167485846459041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0f897d36a44fec12
  have hBridge2 : q11EdgeS001G017082E2AtanP3 = N3.frac (1184650051093850269905966387438240145858922627497881) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fbc6d17450610cf5
  have hBridge3 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (325285731 : Int) * (325285731 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E2AtanDown ^ 2) = (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) := pow_two q11EdgeS001G017082E2AtanDown
  have hBridge10 : (q11EdgeS001G017082E2AtanDown ^ 2) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1184650051093850269905966387438240145858922627497881 : Int) * (105810806792204361 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (125348777672666415437488851764282097102879627221903148167485846459041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E2AtanP3 * (q11EdgeS001G017082E2AtanDown ^ 2)) = N3.frac (125348777672666415437488851764282097102879627221903148167485846459041) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125348777672666415437488851764282097102879627221903148167485846459041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (125348777672666415437488851764282097102879627221903148167485846459041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082E2AtanP3 * (q11EdgeS001G017082E2AtanDown ^ 2)) = q11EdgeS001G017082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E2AtanDown ^ 2) 3 q11EdgeS001G017082E2AtanP3 q11EdgeS001G017082E2AtanP4 q11EdgeS001G017082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_087f25f9cb4783b9 : q11EdgeS001G017082E2AtanP5 = N3.frac (13263255295961485904877302829009601962372779636455819304785089105334820167674688077801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanP5_exact : (q11EdgeS001G017082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G017082E2AtanP5 = N3.frac (13263255295961485904877302829009601962372779636455819304785089105334820167674688077801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_087f25f9cb4783b9
  have hBridge2 : q11EdgeS001G017082E2AtanP4 = N3.frac (125348777672666415437488851764282097102879627221903148167485846459041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0f897d36a44fec12
  have hBridge3 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (325285731 : Int) * (325285731 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E2AtanDown ^ 2) = (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) := pow_two q11EdgeS001G017082E2AtanDown
  have hBridge10 : (q11EdgeS001G017082E2AtanDown ^ 2) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125348777672666415437488851764282097102879627221903148167485846459041 : Int) * (105810806792204361 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (13263255295961485904877302829009601962372779636455819304785089105334820167674688077801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E2AtanP4 * (q11EdgeS001G017082E2AtanDown ^ 2)) = N3.frac (13263255295961485904877302829009601962372779636455819304785089105334820167674688077801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13263255295961485904877302829009601962372779636455819304785089105334820167674688077801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (13263255295961485904877302829009601962372779636455819304785089105334820167674688077801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082E2AtanP4 * (q11EdgeS001G017082E2AtanDown ^ 2)) = q11EdgeS001G017082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E2AtanDown ^ 2) 4 q11EdgeS001G017082E2AtanP4 q11EdgeS001G017082E2AtanP5 q11EdgeS001G017082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f01834391bc652c8 : q11EdgeS001G017082E2AtanP6 = N3.frac (1403395743556662055069741565327416636436889471259651159721964572096031978826546793293353642154659490161) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanP6_exact : (q11EdgeS001G017082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G017082E2AtanP6 = N3.frac (1403395743556662055069741565327416636436889471259651159721964572096031978826546793293353642154659490161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f01834391bc652c8
  have hBridge2 : q11EdgeS001G017082E2AtanP5 = N3.frac (13263255295961485904877302829009601962372779636455819304785089105334820167674688077801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_087f25f9cb4783b9
  have hBridge3 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (325285731 : Int) * (325285731 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (105810806792204361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082E2AtanDown ^ 2) = (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanDown) := pow_two q11EdgeS001G017082E2AtanDown
  have hBridge10 : (q11EdgeS001G017082E2AtanDown ^ 2) = N3.frac (105810806792204361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13263255295961485904877302829009601962372779636455819304785089105334820167674688077801 : Int) * (105810806792204361 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1403395743556662055069741565327416636436889471259651159721964572096031978826546793293353642154659490161 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082E2AtanP5 * (q11EdgeS001G017082E2AtanDown ^ 2)) = N3.frac (1403395743556662055069741565327416636436889471259651159721964572096031978826546793293353642154659490161) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1403395743556662055069741565327416636436889471259651159721964572096031978826546793293353642154659490161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1403395743556662055069741565327416636436889471259651159721964572096031978826546793293353642154659490161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082E2AtanP5 * (q11EdgeS001G017082E2AtanDown ^ 2)) = q11EdgeS001G017082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082E2AtanDown ^ 2) 5 q11EdgeS001G017082E2AtanP5 q11EdgeS001G017082E2AtanP6 q11EdgeS001G017082E2AtanP5_exact hBridge19
def q11EdgeS001G017082E2AtanSeries : QI := ⟨((302933229493605129252046459697752303439485771712031931719870084426586774155986578892824328416539604745375347648632446718285788903975763158395255383501 : Rat) / (5005 * 2 ^ 494)), ((302933229726426109418415258878511705933679934106530696882790624111085705449728772470480272303656014104585265581672640453048487455584503783166410365491 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G017082E2AtanShifted : QI := ⟨((6009566122345347587636184734752215675480605183180404278442082921824492876789906649134633821562923515552270479070137786268349678785818374043333264776752968577880447549 : Rat) / (477313995361328125 * 2 ^ 494)), ((6009566122367551126595530318567505682294698259258241311243167889408952375531424978194133740546481697215680797522103942351851834947215824774711490247641095643276486083 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS001G017082E2AtanPositive : QI := ⟨((32338361902395478240091357932249353551298965668210625722291051519077693962415992738998777612332803041428741670686257217095694328353013776633504820588923975276391062077 : Rat) / (477313995361328125 * 2 ^ 494)), ((32338361902417681779172768762114108723097940729719047109469259406224951747173527322612378980947555964722637395746291945957750654750838103517943336046334273185208837571 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS001G017082E2AtanValue : QI := ⟨((364112698799 : Rat) / 274877906944), ((728225397599 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3fa2c1b8b7aede5a : q11EdgeS001G017082E2AtanSeries.lo = N3.frac (302933229493605129252046459697752303439485771712031931719870084426586774155986578892824328416539604745375347648632446718285788903975763158395255383501) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbf6d7c8435095fe : q11EdgeS001G017082E2AtanSeries.hi = N3.frac (302933229726426109418415258878511705933679934106530696882790624111085705449728772470480272303656014104585265581672640453048487455584503783166410365491) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanSeries_exact : atser q11EdgeS001G017082E2AtanRatio = q11EdgeS001G017082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082E2AtanRatio q11EdgeS001G017082E2AtanDown q11EdgeS001G017082E2AtanUp q11EdgeS001G017082E2AtanH0 q11EdgeS001G017082E2AtanP6 q11EdgeS001G017082E2AtanSeries
    q11EdgeS001G017082E2AtanDown_exact q11EdgeS001G017082E2AtanUp_exact q11EdgeS001G017082E2AtanH0_exact q11EdgeS001G017082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082E2AtanDown = N3.frac (325285731) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G017082E2AtanUp = N3.frac (1301142925) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082E2AtanH0 = N3.frac (948110331524784710013542135171194516923359837424369129455951864610553505850257689765695381355031601202031769059623717) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_da73e192c37caeba
  have hBridge7 : q11EdgeS001G017082E2AtanP6 = N3.frac (1403395743556662055069741565327416636436889471259651159721964572096031978826546793293353642154659490161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f01834391bc652c8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (325285731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325285731 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (325285731 : Int) * (948110331524784710013542135171194516923359837424369129455951864610553505850257689765695381355031601202031769059623717 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (308406762258691939014378073338462818580606975692627069488912934580656927465113849153805440847395224925103382683782883369282127 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanH0) = N3.frac (308406762258691939014378073338462818580606975692627069488912934580656927465113849153805440847395224925103382683782883369282127) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (325285731 : Int) * (1403395743556662055069741565327416636436889471259651159721964572096031978826546793293353642154659490161 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (456504610325117356503323141058612974924934827024899118295157002590359964431969795862134436929790827313108192691 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanP6) = N3.frac (456504610325117356503323141058612974924934827024899118295157002590359964431969795862134436929790827313108192691) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (456504610325117356503323141058612974924934827024899118295157002590359964431969795862134436929790827313108192691 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (456504610325117356503323141058612974924934827024899118295157002590359964431969795862134436929790827313108192691 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanP6) / (13 : Rat)) = N3.frac (456504610325117356503323141058612974924934827024899118295157002590359964431969795862134436929790827313108192691) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((308406762258691939014378073338462818580606975692627069488912934580656927465113849153805440847395224925103382683782883369282127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (456504610325117356503323141058612974924934827024899118295157002590359964431969795862134436929790827313108192691 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (302933229493605129252046459697752303439485771712031931719870084426586774155986578892824328416539604745375347648632446718285788903975763158395255383501 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanH0) - ((q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanP6) / (13 : Rat))) = N3.frac (302933229493605129252046459697752303439485771712031931719870084426586774155986578892824328416539604745375347648632446718285788903975763158395255383501) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((308406762258691939014378073338462818580606975692627069488912934580656927465113849153805440847395224925103382683782883369282127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (456504610325117356503323141058612974924934827024899118295157002590359964431969795862134436929790827313108192691 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (302933229493605129252046459697752303790994321662372296227428903041718764848186395701996649503810496739952520261249189532129305339914700189488563755571 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanH0) + ((q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanP6) / (13 : Rat))) = N3.frac (302933229493605129252046459697752303790994321662372296227428903041718764848186395701996649503810496739952520261249189532129305339914700189488563755571) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1301142925 : Int) * 274877906944 - (325285731 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G017082E2AtanUp - q11EdgeS001G017082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((302933229493605129252046459697752303790994321662372296227428903041718764848186395701996649503810496739952520261249189532129305339914700189488563755571 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (302933229726426109418415258878511705933679934106530696882790624111085705449728772470480272303656014104585265581672640453048487455584503783166410365491 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanH0) + ((q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G017082E2AtanUp - q11EdgeS001G017082E2AtanDown)) = N3.frac (302933229726426109418415258878511705933679934106530696882790624111085705449728772470480272303656014104585265581672640453048487455584503783166410365491) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082E2AtanSeries.lo = N3.frac (302933229493605129252046459697752303439485771712031931719870084426586774155986578892824328416539604745375347648632446718285788903975763158395255383501) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3fa2c1b8b7aede5a
  have hBridge52 : q11EdgeS001G017082E2AtanSeries.hi = N3.frac (302933229726426109418415258878511705933679934106530696882790624111085705449728772470480272303656014104585265581672640453048487455584503783166410365491) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbf6d7c8435095fe
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (302933229493605129252046459697752303439485771712031931719870084426586774155986578892824328416539604745375347648632446718285788903975763158395255383501 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (302933229493605129252046459697752303439485771712031931719870084426586774155986578892824328416539604745375347648632446718285788903975763158395255383501 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanH0) - ((q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanP6) / (13 : Rat))) = q11EdgeS001G017082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (302933229726426109418415258878511705933679934106530696882790624111085705449728772470480272303656014104585265581672640453048487455584503783166410365491 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (302933229726426109418415258878511705933679934106530696882790624111085705449728772470480272303656014104585265581672640453048487455584503783166410365491 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanH0) + ((q11EdgeS001G017082E2AtanDown * q11EdgeS001G017082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G017082E2AtanUp - q11EdgeS001G017082E2AtanDown)) = q11EdgeS001G017082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b9869d5888d29b7e : q11EdgeS001G017082E2AtanShifted.lo = N3.frac (6009566122345347587636184734752215675480605183180404278442082921824492876789906649134633821562923515552270479070137786268349678785818374043333264776752968577880447549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fca124b4de029e09 : q11EdgeS001G017082E2AtanShifted.hi = N3.frac (6009566122367551126595530318567505682294698259258241311243167889408952375531424978194133740546481697215680797522103942351851834947215824774711490247641095643276486083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanShifted_exact : atanS q11EdgeS001G017082E2AtanReduced = q11EdgeS001G017082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082E2AtanReduced q11EdgeS001G017082E2AtanRatio q11EdgeS001G017082E2AtanIndex q11EdgeS001G017082E2AtanSeries q11EdgeS001G017082E2AtanShifted
    q11EdgeS001G017082E2AtanIndex_exact q11EdgeS001G017082E2AtanRatio_exact q11EdgeS001G017082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G017082E2AtanSeries.lo = N3.frac (302933229493605129252046459697752303439485771712031931719870084426586774155986578892824328416539604745375347648632446718285788903975763158395255383501) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3fa2c1b8b7aede5a
  have hBridge9 : q11EdgeS001G017082E2AtanSeries.hi = N3.frac (302933229726426109418415258878511705933679934106530696882790624111085705449728772470480272303656014104585265581672640453048487455584503783166410365491) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbf6d7c8435095fe
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (302933229493605129252046459697752303439485771712031931719870084426586774155986578892824328416539604745375347648632446718285788903975763158395255383501 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (6009566122345347587636184734752215675480605183180404278442082921824492876789906649134633821562923515552270479070137786268349678785818374043333264776752968577880447549 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G017082E2AtanSeries.lo) = N3.frac (6009566122345347587636184734752215675480605183180404278442082921824492876789906649134633821562923515552270479070137786268349678785818374043333264776752968577880447549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (302933229726426109418415258878511705933679934106530696882790624111085705449728772470480272303656014104585265581672640453048487455584503783166410365491 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (6009566122367551126595530318567505682294698259258241311243167889408952375531424978194133740546481697215680797522103942351851834947215824774711490247641095643276486083 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G017082E2AtanSeries.hi) = N3.frac (6009566122367551126595530318567505682294698259258241311243167889408952375531424978194133740546481697215680797522103942351851834947215824774711490247641095643276486083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G017082E2AtanShifted.lo = N3.frac (6009566122345347587636184734752215675480605183180404278442082921824492876789906649134633821562923515552270479070137786268349678785818374043333264776752968577880447549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b9869d5888d29b7e
  have hBridge21 : q11EdgeS001G017082E2AtanShifted.hi = N3.frac (6009566122367551126595530318567505682294698259258241311243167889408952375531424978194133740546481697215680797522103942351851834947215824774711490247641095643276486083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fca124b4de029e09
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (6009566122345347587636184734752215675480605183180404278442082921824492876789906649134633821562923515552270479070137786268349678785818374043333264776752968577880447549 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (6009566122345347587636184734752215675480605183180404278442082921824492876789906649134633821562923515552270479070137786268349678785818374043333264776752968577880447549 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G017082E2AtanSeries.lo) = q11EdgeS001G017082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (6009566122367551126595530318567505682294698259258241311243167889408952375531424978194133740546481697215680797522103942351851834947215824774711490247641095643276486083 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (6009566122367551126595530318567505682294698259258241311243167889408952375531424978194133740546481697215680797522103942351851834947215824774711490247641095643276486083 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G017082E2AtanSeries.hi) = q11EdgeS001G017082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G017082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c8d9c3735e130cd4 : q11EdgeS001G017082E2AtanPositive.lo = N3.frac (32338361902395478240091357932249353551298965668210625722291051519077693962415992738998777612332803041428741670686257217095694328353013776633504820588923975276391062077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8120329c746f7bbb : q11EdgeS001G017082E2AtanPositive.hi = N3.frac (32338361902417681779172768762114108723097940729719047109469259406224951747173527322612378980947555964722637395746291945957750654750838103517943336046334273185208837571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G017082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082E2AtanPositive_exact : atanP q11EdgeS001G017082E2AtanMagnitude = q11EdgeS001G017082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082E2AtanMagnitude q11EdgeS001G017082E2AtanReduced q11EdgeS001G017082E2AtanShifted q11EdgeS001G017082E2AtanPositive
    q11EdgeS001G017082E2AtanReduced_exact q11EdgeS001G017082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082E2AtanMagnitude = N3.frac (502765589398078060289) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (1 : Int) * 126323733725000000000 < (502765589398078060289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376441855673078060288 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082E2AtanShifted.lo = N3.frac (6009566122345347587636184734752215675480605183180404278442082921824492876789906649134633821562923515552270479070137786268349678785818374043333264776752968577880447549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b9869d5888d29b7e
  have hBridge24 : q11EdgeS001G017082E2AtanShifted.hi = N3.frac (6009566122367551126595530318567505682294698259258241311243167889408952375531424978194133740546481697215680797522103942351851834947215824774711490247641095643276486083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fca124b4de029e09
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (6009566122367551126595530318567505682294698259258241311243167889408952375531424978194133740546481697215680797522103942351851834947215824774711490247641095643276486083 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (32338361902395478240091357932249353551298965668210625722291051519077693962415992738998777612332803041428741670686257217095694328353013776633504820588923975276391062077 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082E2AtanShifted.hi) = N3.frac (32338361902395478240091357932249353551298965668210625722291051519077693962415992738998777612332803041428741670686257217095694328353013776633504820588923975276391062077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (6009566122345347587636184734752215675480605183180404278442082921824492876789906649134633821562923515552270479070137786268349678785818374043333264776752968577880447549 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (32338361902417681779172768762114108723097940729719047109469259406224951747173527322612378980947555964722637395746291945957750654750838103517943336046334273185208837571 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082E2AtanShifted.lo) = N3.frac (32338361902417681779172768762114108723097940729719047109469259406224951747173527322612378980947555964722637395746291945957750654750838103517943336046334273185208837571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082E2AtanPositive.lo = N3.frac (32338361902395478240091357932249353551298965668210625722291051519077693962415992738998777612332803041428741670686257217095694328353013776633504820588923975276391062077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c8d9c3735e130cd4
  have hBridge46 : q11EdgeS001G017082E2AtanPositive.hi = N3.frac (32338361902417681779172768762114108723097940729719047109469259406224951747173527322612378980947555964722637395746291945957750654750838103517943336046334273185208837571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8120329c746f7bbb
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (32338361902395478240091357932249353551298965668210625722291051519077693962415992738998777612332803041428741670686257217095694328353013776633504820588923975276391062077 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (32338361902395478240091357932249353551298965668210625722291051519077693962415992738998777612332803041428741670686257217095694328353013776633504820588923975276391062077 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082E2AtanShifted.hi) = q11EdgeS001G017082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (32338361902417681779172768762114108723097940729719047109469259406224951747173527322612378980947555964722637395746291945957750654750838103517943336046334273185208837571 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (32338361902417681779172768762114108723097940729719047109469259406224951747173527322612378980947555964722637395746291945957750654750838103517943336046334273185208837571 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082E2AtanShifted.lo) = q11EdgeS001G017082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082E2AtanValue_exact : atanI q11EdgeS001G017082E2AtanArgument = q11EdgeS001G017082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082E2AtanArgument q11EdgeS001G017082E2AtanMagnitude q11EdgeS001G017082E2AtanPositive q11EdgeS001G017082E2AtanValue
    q11EdgeS001G017082E2AtanMagnitude_exact q11EdgeS001G017082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082E2AtanArgument = N3.frac (502765589398078060289) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (0 : Int) * 126323733725000000000 ≤ (502765589398078060289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 502765589398078060289 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082E2AtanPositive.lo = N3.frac (32338361902395478240091357932249353551298965668210625722291051519077693962415992738998777612332803041428741670686257217095694328353013776633504820588923975276391062077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c8d9c3735e130cd4
  have hBridge10 : q11EdgeS001G017082E2AtanPositive.hi = N3.frac (32338361902417681779172768762114108723097940729719047109469259406224951747173527322612378980947555964722637395746291945957750654750838103517943336046334273185208837571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8120329c746f7bbb
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1456450795196 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (32338361902395478240091357932249353551298965668210625722291051519077693962415992738998777612332803041428741670686257217095694328353013776633504820588923975276391062077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4448894918296103319762370009064167504462959741185636303270263106391067060695479051293778117715227846472595995740934168238837224507198468961910180457516167019733450752 rfl
  have hInt13 : (32338361902395478240091357932249353551298965668210625722291051519077693962415992738998777612332803041428741670686257217095694328353013776633504820588923975276391062077 : Int) * 1099511627776 < ((1456450795196 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19964154291596929677214027077052703370961624171374020899932987804429222865543469274803303203898486709238238051544441062373220772797235699722437211542483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS001G017082E2AtanPositive.lo) = N3.frac (1456450795196) 1099511627776 := root129_rdn_cert (1456450795196 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1456450795198 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (32338361902417681779172768762114108723097940729719047109469259406224951747173527322612378980947555964722637395746291945957750654750838103517943336046334273185208837571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4448895106193123649977925799352896756592497177069268491870128129015468644061747744385081735027269595928302002665918537897363424803275074643696643686837324190995972095 rfl
  have hInt17 : (32338361902417681779172768762114108723097940729719047109469259406224951747173527322612378980947555964722637395746291945957750654750838103517943336046334273185208837571 : Int) * 1099511627776 ≤ (1456450795198 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19964154103699909346998471286763974118832086735490388711333122781804821282177200581711999586586444959782532044619456692714694572501159094040650748313162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS001G017082E2AtanPositive.hi) = N3.frac (1456450795198) 1099511627776 := root129_rup_cert (1456450795198 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082E2AtanValue.lo = N3.frac (364112698799) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G017082E2AtanValue.hi = N3.frac (728225397599) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1456450795196 : Int) * 274877906944 = (364112698799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082E2AtanPositive.lo) = q11EdgeS001G017082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1456450795198 : Int) * 549755813888 = (728225397599 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082E2AtanPositive.hi) = q11EdgeS001G017082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082E2 : EV := ⟨⟨((-683820703411 : Rat) / 1099511627776), ((-341910351551 : Rat) / 549755813888)⟩, ⟨((-969891858107 : Rat) / 1099511627776), ((-242472964335 : Rat) / 274877906944)⟩, ⟨((364112698799 : Rat) / 274877906944), ((728225397599 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G017082E2AtU_exact : edge q11EdgeS001G017082E2U q11EdgeS001G017082Y = q11EdgeS001G017082E2 := by
  refine q11Edge082_exact q11EdgeS001G017082E2U q11EdgeS001G017082Y q11EdgeS001G017082E2LogArgument q11EdgeS001G017082E2AtanArgument q11EdgeS001G017082E2LogValue q11EdgeS001G017082E2AtanValue q11EdgeS001G017082E2
    q11EdgeS001G017082E2LogArgument_exact q11EdgeS001G017082E2AtanArgument_exact q11EdgeS001G017082E2LogValue_exact q11EdgeS001G017082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082E2U = N3.frac (502765589398078060289) (1252434383128044805000) := rfl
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
  have hInt18 : (0 : Int) * 1252434383128044805000 ≤ (502765589398078060289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 502765589398078060289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082E2LogValue.lo = N3.frac (-969891858107) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G017082E2LogValue.hi = N3.frac (-242472964335) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-969891858107 : Int) * (1099511627776 : Int) = (-969891858107 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.lo) = N3.frac (-969891858107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-242472964335 : Int) * (274877906944 : Int) = (-242472964335 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.hi) = N3.frac (-242472964335) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082E2AtanValue.lo = N3.frac (364112698799) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G017082E2AtanValue.hi = N3.frac (728225397599) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-969891858107 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2069403485883 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2069403485883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (502765589398078060289 : Int) * (-2069403485883 : Int) * (1377066167275746974181810503680000 : Int) = (-1040424863282403805702599634400187 : Int) * 1252434383128044805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1040424863282403805702599634400187) (1377066167275746974181810503680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075832943184177323579539456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (364112698799 : Int) * (1075832943184177323579539456 : Int) = (143737736278050010300859375 : Int) * 250486876625608961 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082E2AtanValue.lo) = N3.frac (143737736278050010300859375) (1075832943184177323579539456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075832943184177323579539456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1040424863282403805702599634400187 : Int) * 1075832943184177323579539456 + (143737736278050010300859375 : Int) * 1377066167275746974181810503680000) * (1377066167275746974181810503680000 : Int) = (-856440560846499792517499634400187 : Int) * 1377066167275746974181810503680000 * 1075832943184177323579539456 := rfl
  have hBridge57 : ((q11EdgeS001G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082E2AtanValue.lo)) = N3.frac (-856440560846499792517499634400187) (1377066167275746974181810503680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-242472964335 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-517350871279 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.hi) - (1 : Rat)) = N3.frac (-517350871279) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344266541818936743545452625920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (502765589398078060289 : Int) * (-517350871279 : Int) * (344266541818936743545452625920000 : Int) = (-260106215724195649658568440539631 : Int) * 1252434383128044805000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.hi) - (1 : Rat))) = N3.frac (-260106215724195649658568440539631) (344266541818936743545452625920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (728225397599 : Int) * (2151665886368354647159078912 : Int) = (287475472556494782269609375 : Int) * 250486876625608961 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082E2AtanValue.hi) = N3.frac (287475472556494782269609375) (2151665886368354647159078912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344266541818936743545452625920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344266541818936743545452625920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-260106215724195649658568440539631 : Int) * 2151665886368354647159078912 + (287475472556494782269609375 : Int) * 344266541818936743545452625920000) * (344266541818936743545452625920000 : Int) = (-214110140115156484495430940539631 : Int) * 344266541818936743545452625920000 * 2151665886368354647159078912 := rfl
  have hBridge77 : ((q11EdgeS001G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082E2AtanValue.hi)) = N3.frac (-214110140115156484495430940539631) (344266541818936743545452625920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1377066167275746974181810503680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-683820703411 : Int) * 1377066167275746974181810503680000 ≤ (-856440560846499792517499634400187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265726142498226843131310283685888 rfl
  have hInt80 : (-856440560846499792517499634400187 : Int) * 1099511627776 < ((-683820703411 : Int)+1) * 1377066167275746974181810503680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111340024777520131050500219994111 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082E2AtanValue.lo))) = N3.frac (-683820703411) 1099511627776 := root129_rdn_cert (-683820703411 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344266541818936743545452625920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-683820703102 : Int)-1) * 344266541818936743545452625920000 < (-214110140115156484495430940539631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100534134599632227667693581369343 rfl
  have hInt84 : (-214110140115156484495430940539631 : Int) * 1099511627776 ≤ (-683820703102 : Int) * 344266541818936743545452625920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243732407219304515877759044550656 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082E2AtanValue.hi))) = N3.frac (-683820703102) 1099511627776 := root129_rup_cert (-683820703102 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082E2.g.lo = N3.frac (-683820703411) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-683820703411 : Int) * 1099511627776 = (-683820703411 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082E2AtanValue.lo))) = q11EdgeS001G017082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082E2.g.hi = N3.frac (-341910351551) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-683820703102 : Int) * 549755813888 = (-341910351551 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082E2AtanValue.hi))) = q11EdgeS001G017082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082E2.l.lo = N3.frac (-969891858107) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-969891858107 : Int) * 1099511627776 = (-969891858107 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.lo) = q11EdgeS001G017082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082E2.l.hi = N3.frac (-242472964335) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-242472964335 : Int) * 274877906944 = (-242472964335 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082E2LogValue.hi) = q11EdgeS001G017082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082E2.a.lo = N3.frac (364112698799) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (364112698799 : Int) * 274877906944 = (364112698799 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G017082E2AtanValue.lo = q11EdgeS001G017082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082E2.a.hi = N3.frac (728225397599) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (728225397599 : Int) * 549755813888 = (728225397599 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G017082E2AtanValue.hi = q11EdgeS001G017082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082E2_exact : edge (q11EdgeS001G017082X - 2) q11EdgeS001G017082Y = q11EdgeS001G017082E2 := by
  rw [q11EdgeS001G017082E2U_exact]
  exact q11EdgeS001G017082E2AtU_exact

end Li2Lean.P0.Q11Data
end
