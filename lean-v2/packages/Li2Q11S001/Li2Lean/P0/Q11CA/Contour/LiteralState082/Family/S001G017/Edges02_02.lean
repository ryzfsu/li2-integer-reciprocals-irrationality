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
def q11EdgeS001G017082P02U : Rat := ((2381417164090145267789 : Rat) / 1252434383128044805000)
def q11EdgeS001G017082P02LogArgument : Rat := ((5687105395125374574315953030096750520948521 : Rat) / 1568591884041326121709456102087488025000000)
def q11EdgeS001G017082P02AtanArgument : Rat := ((2381417164090145267789 : Rat) / 126323733725000000000)
theorem q11EdgeS001G017082P02U_exact : q11EdgeS001G017082X - pinnedEdge 2 = q11EdgeS001G017082P02U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 32 - (16 : Int) * 1252434383128044805000) * (1252434383128044805000 : Int) = (2381417164090145267789 : Int) * 1252434383128044805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G017082X - pinnedEdge 2) = N3.frac (2381417164090145267789) (1252434383128044805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082P02U = N3.frac (2381417164090145267789) (1252434383128044805000) := rfl
  have hInt9 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2381417164090145267789 : Int) * 1252434383128044805000 = (2381417164090145267789 : Int) * 1252434383128044805000 := rfl
  have hBridge12 : (q11EdgeS001G017082X - pinnedEdge 2) = q11EdgeS001G017082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082P02LogArgument_exact : q11EdgeS001G017082P02U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082P02LogArgument := by
  have hBridge1 : q11EdgeS001G017082P02U = N3.frac (2381417164090145267789) (1252434383128044805000) := rfl
  have hInt2 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381417164090145267789 : Int) * (2381417164090145267789 : Int) * (1568591884041326121709456102087488025000000 : Int) = (5671147709423149871940328030096750520948521 : Int) * 1252434383128044805000 * 1252434383128044805000 := rfl
  have hBridge6 : (q11EdgeS001G017082P02U * q11EdgeS001G017082P02U) = N3.frac (5671147709423149871940328030096750520948521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02U ^ 2) = (q11EdgeS001G017082P02U * q11EdgeS001G017082P02U) := pow_two q11EdgeS001G017082P02U
  have hBridge8 : (q11EdgeS001G017082P02U ^ 2) = N3.frac (5671147709423149871940328030096750520948521) (1568591884041326121709456102087488025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5671147709423149871940328030096750520948521 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 1568591884041326121709456102087488025000000) * (1568591884041326121709456102087488025000000 : Int) = (5687105395125374574315953030096750520948521 : Int) * 1568591884041326121709456102087488025000000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082P02U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (5687105395125374574315953030096750520948521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082P02LogArgument = N3.frac (5687105395125374574315953030096750520948521) (1568591884041326121709456102087488025000000) := rfl
  have hInt23 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5687105395125374574315953030096750520948521 : Int) * 1568591884041326121709456102087488025000000 = (5687105395125374574315953030096750520948521 : Int) * 1568591884041326121709456102087488025000000 := rfl
  have hBridge26 : ((q11EdgeS001G017082P02U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082P02AtanArgument_exact : q11EdgeS001G017082P02U / q11EdgeS001G017082Y = q11EdgeS001G017082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G017082P02U = N3.frac (2381417164090145267789) (1252434383128044805000) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2381417164090145267789 : Int) * 250486876625608961 * (126323733725000000000 : Int) = (2381417164090145267789 : Int) * 1252434383128044805000 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082P02U / q11EdgeS001G017082Y) = N3.frac (2381417164090145267789) (126323733725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082P02AtanArgument = N3.frac (2381417164090145267789) (126323733725000000000) := rfl
  have hInt10 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2381417164090145267789 : Int) * 126323733725000000000 = (2381417164090145267789 : Int) * 126323733725000000000 := rfl
  have hBridge13 : (q11EdgeS001G017082P02U / q11EdgeS001G017082Y) = q11EdgeS001G017082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082P02LogK : Int := 2
def q11EdgeS001G017082P02LogDown : Rat := ((996600609429 : Rat) / 1099511627776)
def q11EdgeS001G017082P02LogUp : Rat := ((498300304715 : Rat) / 549755813888)
def q11EdgeS001G017082P02LogY : Rat := ((-102911018347 : Rat) / 2096112237205)
theorem q11EdgeS001G017082P02LogK_exact : logRed q11EdgeS001G017082P02LogArgument = q11EdgeS001G017082P02LogK := by
  have hBridge1 : q11EdgeS001G017082P02LogArgument = N3.frac (5687105395125374574315953030096750520948521) (1568591884041326121709456102087488025000000) := rfl
  have hInt2 : (1568591884041326121709456102087488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-706511780674247171766412018708631696006119 : Int) * 5687105395125374574315953030096750520948521 + (2561537516846088711933545716781299540005732 : Int) * 1568591884041326121709456102087488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082P02LogArgument.num = (5687105395125374574315953030096750520948521 : Int) ∧ q11EdgeS001G017082P02LogArgument.den = (1568591884041326121709456102087488025000000 : Nat) := N3.canonical hInt2 (-706511780674247171766412018708631696006119) (2561537516846088711933545716781299540005732) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5687105395125374574315953030096750520948521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5687105395125374574315953030096750520948521 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5687105395125374574315953030096750520948521 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (5687105395125374574315953030096750520948521 : Int) * 1 * (6274367536165304486837824408349952100000000 : Int) = (5687105395125374574315953030096750520948521 : Int) * 1568591884041326121709456102087488025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082P02LogArgument / pow2z (2 : Int)) = N3.frac (5687105395125374574315953030096750520948521) (6274367536165304486837824408349952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (5687105395125374574315953030096750520948521 : Int) * 3 ≤ (4 : Int) * 6274367536165304486837824408349952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8036153959285094224403438543109556837154437 rfl
  have hBridge42 : (q11EdgeS001G017082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6274367536165304486837824408349952100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6274367536165304486837824408349952099999999 rfl
  have hInt45 : (2 : Int) * 6274367536165304486837824408349952100000000 ≤ (5687105395125374574315953030096750520948521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4512581113045514749272210273590347362845563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G017082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G017082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5687105395125374574315953030096750520948521 : Int) - (Nat.log2 1568591884041326121709456102087488025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G017082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G017082P02LogDown_exact : rdn (q11EdgeS001G017082P02LogArgument / pow2z q11EdgeS001G017082P02LogK) = q11EdgeS001G017082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G017082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P02LogArgument = N3.frac (5687105395125374574315953030096750520948521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6274367536165304486837824408349952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5687105395125374574315953030096750520948521 : Int) * 1 * (6274367536165304486837824408349952100000000 : Int) = (5687105395125374574315953030096750520948521 : Int) * 1568591884041326121709456102087488025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P02LogArgument / pow2z q11EdgeS001G017082P02LogK) = N3.frac (5687105395125374574315953030096750520948521) (6274367536165304486837824408349952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6274367536165304486837824408349952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (996600609429 : Int) * 6274367536165304486837824408349952100000000 ≤ (5687105395125374574315953030096750520948521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4096604539932683396384064893325961309719296 rfl
  have hInt18 : (5687105395125374574315953030096750520948521 : Int) * 1099511627776 < ((996600609429 : Int)+1) * 6274367536165304486837824408349952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2177762996232621090453759515023990790280703 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082P02LogArgument / pow2z q11EdgeS001G017082P02LogK)) = N3.frac (996600609429) 1099511627776 := root129_rdn_cert (996600609429 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P02LogDown = N3.frac (996600609429) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996600609429 : Int) * 1099511627776 = (996600609429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082P02LogArgument / pow2z q11EdgeS001G017082P02LogK)) = q11EdgeS001G017082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P02LogUp_exact : rup (q11EdgeS001G017082P02LogArgument / pow2z q11EdgeS001G017082P02LogK) = q11EdgeS001G017082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G017082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P02LogArgument = N3.frac (5687105395125374574315953030096750520948521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6274367536165304486837824408349952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5687105395125374574315953030096750520948521 : Int) * 1 * (6274367536165304486837824408349952100000000 : Int) = (5687105395125374574315953030096750520948521 : Int) * 1568591884041326121709456102087488025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P02LogArgument / pow2z q11EdgeS001G017082P02LogK) = N3.frac (5687105395125374574315953030096750520948521) (6274367536165304486837824408349952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6274367536165304486837824408349952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((996600609430 : Int)-1) * 6274367536165304486837824408349952100000000 < (5687105395125374574315953030096750520948521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4096604539932683396384064893325961309719295 rfl
  have hInt18 : (5687105395125374574315953030096750520948521 : Int) * 1099511627776 ≤ (996600609430 : Int) * 6274367536165304486837824408349952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2177762996232621090453759515023990790280704 rfl
  have hBridge19 : (rup (q11EdgeS001G017082P02LogArgument / pow2z q11EdgeS001G017082P02LogK)) = N3.frac (996600609430) 1099511627776 := root129_rup_cert (996600609430 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P02LogUp = N3.frac (498300304715) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996600609430 : Int) * 549755813888 = (498300304715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082P02LogArgument / pow2z q11EdgeS001G017082P02LogK)) = q11EdgeS001G017082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P02LogY_exact : logCoordinate q11EdgeS001G017082P02LogDown = q11EdgeS001G017082P02LogY := by
  have hBridge1 : q11EdgeS001G017082P02LogDown = N3.frac (996600609429) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((996600609429 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-102911018347 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082P02LogDown - (1 : Rat)) = N3.frac (-102911018347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((996600609429 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2096112237205 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082P02LogDown + (1 : Rat)) = N3.frac (2096112237205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102911018347 : Int) * 1099511627776 * (2096112237205 : Int) = (-102911018347 : Int) * 1099511627776 * (2096112237205 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082P02LogDown - (1 : Rat)) / (q11EdgeS001G017082P02LogDown + (1 : Rat))) = N3.frac (-102911018347) (2096112237205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082P02LogDown = ((q11EdgeS001G017082P02LogDown - (1 : Rat)) / (q11EdgeS001G017082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082P02LogDown = N3.frac (-102911018347) (2096112237205) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt23 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102911018347 : Int) * 2096112237205 = (-102911018347 : Int) * 2096112237205 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082P02LogDown = q11EdgeS001G017082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082P02LogH0 : Rat := ((162229503622997439610650052134165179723939761363045653403135551301310553648794879845942604638841917195820185173695921664915716 : Rat) / 162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875)
def q11EdgeS001G017082P02LogH1 : Rat := ((12315695352237313343040477647136042906178828821938107588226815419380837692556025640001846260697081249 : Rat) / 36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875)
def q11EdgeS001G017082P02LogH2 : Rat := ((1682290105372748588246110666923436371074673159824462690102501769993955567136 : Rat) / 8396966007424269993774206891829316459474282562140051463325707059896804046875)
def q11EdgeS001G017082P02LogH3 : Rat := ((273533381971953536565198114733739389874320071173129 : Rat) / 1911143634503072596268219933334948134339407205461875)
def q11EdgeS001G017082P02LogH4 : Rat := ((48425867719841001183843956 : Rat) / 434974964585094468434990475)
def q11EdgeS001G017082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P02LogP1 : Rat := ((10590677697216570612409 : Rat) / 4393686510960550186212025)
def q11EdgeS001G017082P02LogP2 : Rat := ((112162454086320482918378158314305209304783281 : Rat) / 19304481156596692891598181144797455902418254600625)
def q11EdgeS001G017082P02LogP3 : Rat := ((1187876400957071942608707804206321077542263803789659697299194333929 : Rat) / 84817838458831010038123301937669863227012955173131832962885929897947515625)
def q11EdgeS001G017082P02LogP4 : Rat := ((12580416106665950396631977644327966572560961463637745883973308984076422761714306377124961 : Rat) / 372662992725396789699908519674117788564567929362060356007274107037021964033789055188443978250390625)
def q11EdgeS001G017082P02LogP5 : Rat := ((133235132282571202315499281899373397982807811651689959980415548811968317270922462540804649855485423912490241049 : Rat) / 1637364364271765516358505415428893190859255980292226713673722157489863681798801804950377784299762944078291253904945322265625)
def q11EdgeS001G017082P02LogP6 : Rat := ((1411050343950726348370063573553824762605174505811429564546165130027683001444292241507286646939200177309438167212499168481217960577041 : Rat) / 7194065720828352768105727868153143379987311044207085280213110038246231451114208817682398325737170297768681691539610585444847357950022067109619140625)
theorem q11EdgeS001G017082P02LogH6_exact : hsum (q11EdgeS001G017082P02LogY ^ 2) 6 0 = q11EdgeS001G017082P02LogH6 := by
  have hBridge1 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt2 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge6 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge8 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082P02LogH5_exact : hsum (q11EdgeS001G017082P02LogY ^ 2) 5 1 = q11EdgeS001G017082P02LogH5 := by
  have hBridge1 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt2 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge6 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge8 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10590677697216570612409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4393686510960550186212025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH6)) = q11EdgeS001G017082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P02LogY ^ 2) 5 0 q11EdgeS001G017082P02LogH6 q11EdgeS001G017082P02LogH5 q11EdgeS001G017082P02LogH6_exact hBridge32
theorem q11EdgeS001G017082P02LogH4_exact : hsum (q11EdgeS001G017082P02LogY ^ 2) 4 2 = q11EdgeS001G017082P02LogH4 := by
  have hBridge1 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt2 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge6 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge8 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P02LogH4 = N3.frac (48425867719841001183843956) (434974964585094468434990475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48330551620566052048332275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10590677697216570612409 : Int) * (1 : Int) * (48330551620566052048332275 : Int) = (10590677697216570612409 : Int) * 4393686510960550186212025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH5) = N3.frac (10590677697216570612409) (48330551620566052048332275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48330551620566052048332275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (434974964585094468434990475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48330551620566052048332275 + (10590677697216570612409 : Int) * 9) * (434974964585094468434990475 : Int) = (48425867719841001183843956 : Int) * 9 * 48330551620566052048332275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH5)) = N3.frac (48425867719841001183843956) (434974964585094468434990475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (434974964585094468434990475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (434974964585094468434990475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48425867719841001183843956 : Int) * 434974964585094468434990475 = (48425867719841001183843956 : Int) * 434974964585094468434990475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH5)) = q11EdgeS001G017082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P02LogY ^ 2) 4 1 q11EdgeS001G017082P02LogH5 q11EdgeS001G017082P02LogH4 q11EdgeS001G017082P02LogH5_exact hBridge32
theorem q11EdgeS001G017082P02LogH3_exact : hsum (q11EdgeS001G017082P02LogY ^ 2) 3 3 = q11EdgeS001G017082P02LogH3 := by
  have hBridge1 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt2 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge6 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge8 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P02LogH3 = N3.frac (273533381971953536565198114733739389874320071173129) (1911143634503072596268219933334948134339407205461875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P02LogH4 = N3.frac (48425867719841001183843956) (434974964585094468434990475) := rfl
  have hInt19 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (434974964585094468434990475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1911143634503072596268219933334948134339407205461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10590677697216570612409 : Int) * (48425867719841001183843956 : Int) * (1911143634503072596268219933334948134339407205461875 : Int) = (512862757228879955452409971603942111547613250004 : Int) * 4393686510960550186212025 * 434974964585094468434990475 := rfl
  have hBridge23 : ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH4) = N3.frac (512862757228879955452409971603942111547613250004) (1911143634503072596268219933334948134339407205461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1911143634503072596268219933334948134339407205461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1911143634503072596268219933334948134339407205461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1911143634503072596268219933334948134339407205461875 + (512862757228879955452409971603942111547613250004 : Int) * 7) * (1911143634503072596268219933334948134339407205461875 : Int) = (273533381971953536565198114733739389874320071173129 : Int) * 7 * 1911143634503072596268219933334948134339407205461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH4)) = N3.frac (273533381971953536565198114733739389874320071173129) (1911143634503072596268219933334948134339407205461875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1911143634503072596268219933334948134339407205461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1911143634503072596268219933334948134339407205461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273533381971953536565198114733739389874320071173129 : Int) * 1911143634503072596268219933334948134339407205461875 = (273533381971953536565198114733739389874320071173129 : Int) * 1911143634503072596268219933334948134339407205461875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH4)) = q11EdgeS001G017082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P02LogY ^ 2) 3 2 q11EdgeS001G017082P02LogH4 q11EdgeS001G017082P02LogH3 q11EdgeS001G017082P02LogH4_exact hBridge32
theorem q11EdgeS001G017082P02LogH2_exact : hsum (q11EdgeS001G017082P02LogY ^ 2) 2 4 = q11EdgeS001G017082P02LogH2 := by
  have hBridge1 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt2 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge6 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge8 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P02LogH2 = N3.frac (1682290105372748588246110666923436371074673159824462690102501769993955567136) (8396966007424269993774206891829316459474282562140051463325707059896804046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P02LogH3 = N3.frac (273533381971953536565198114733739389874320071173129) (1911143634503072596268219933334948134339407205461875) := rfl
  have hInt19 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1911143634503072596268219933334948134339407205461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8396966007424269993774206891829316459474282562140051463325707059896804046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10590677697216570612409 : Int) * (273533381971953536565198114733739389874320071173129 : Int) * (8396966007424269993774206891829316459474282562140051463325707059896804046875 : Int) = (2896903887894589491269288557573079179816647396452397437360358014594757761 : Int) * 4393686510960550186212025 * 1911143634503072596268219933334948134339407205461875 := rfl
  have hBridge23 : ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH3) = N3.frac (2896903887894589491269288557573079179816647396452397437360358014594757761) (8396966007424269993774206891829316459474282562140051463325707059896804046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8396966007424269993774206891829316459474282562140051463325707059896804046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8396966007424269993774206891829316459474282562140051463325707059896804046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8396966007424269993774206891829316459474282562140051463325707059896804046875 + (2896903887894589491269288557573079179816647396452397437360358014594757761 : Int) * 5) * (8396966007424269993774206891829316459474282562140051463325707059896804046875 : Int) = (1682290105372748588246110666923436371074673159824462690102501769993955567136 : Int) * 5 * 8396966007424269993774206891829316459474282562140051463325707059896804046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH3)) = N3.frac (1682290105372748588246110666923436371074673159824462690102501769993955567136) (8396966007424269993774206891829316459474282562140051463325707059896804046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8396966007424269993774206891829316459474282562140051463325707059896804046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8396966007424269993774206891829316459474282562140051463325707059896804046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1682290105372748588246110666923436371074673159824462690102501769993955567136 : Int) * 8396966007424269993774206891829316459474282562140051463325707059896804046875 = (1682290105372748588246110666923436371074673159824462690102501769993955567136 : Int) * 8396966007424269993774206891829316459474282562140051463325707059896804046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH3)) = q11EdgeS001G017082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P02LogY ^ 2) 2 3 q11EdgeS001G017082P02LogH3 q11EdgeS001G017082P02LogH2 q11EdgeS001G017082P02LogH3_exact hBridge32
theorem q11EdgeS001G017082P02LogH1_exact : hsum (q11EdgeS001G017082P02LogY ^ 2) 1 5 = q11EdgeS001G017082P02LogH1 := by
  have hBridge1 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt2 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge6 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge8 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P02LogH1 = N3.frac (12315695352237313343040477647136042906178828821938107588226815419380837692556025640001846260697081249) (36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P02LogH2 = N3.frac (1682290105372748588246110666923436371074673159824462690102501769993955567136) (8396966007424269993774206891829316459474282562140051463325707059896804046875) := rfl
  have hInt19 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8396966007424269993774206891829316459474282562140051463325707059896804046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10590677697216570612409 : Int) * (1682290105372748588246110666923436371074673159824462690102501769993955567136 : Int) * (36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875 : Int) = (17816592299219282943496497890155883548087152990115839986769887159112879440986818783194978434190624 : Int) * 4393686510960550186212025 * 8396966007424269993774206891829316459474282562140051463325707059896804046875 := rfl
  have hBridge23 : ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH2) = N3.frac (17816592299219282943496497890155883548087152990115839986769887159112879440986818783194978434190624) (36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875 + (17816592299219282943496497890155883548087152990115839986769887159112879440986818783194978434190624 : Int) * 3) * (36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875 : Int) = (12315695352237313343040477647136042906178828821938107588226815419380837692556025640001846260697081249 : Int) * 3 * 36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH2)) = N3.frac (12315695352237313343040477647136042906178828821938107588226815419380837692556025640001846260697081249) (36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12315695352237313343040477647136042906178828821938107588226815419380837692556025640001846260697081249 : Int) * 36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875 = (12315695352237313343040477647136042906178828821938107588226815419380837692556025640001846260697081249 : Int) * 36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH2)) = q11EdgeS001G017082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P02LogY ^ 2) 1 4 q11EdgeS001G017082P02LogH2 q11EdgeS001G017082P02LogH1 q11EdgeS001G017082P02LogH2_exact hBridge32
theorem q11EdgeS001G017082P02LogH0_exact : hsum (q11EdgeS001G017082P02LogY ^ 2) 0 6 = q11EdgeS001G017082P02LogH0 := by
  have hBridge1 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt2 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge6 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge8 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P02LogH0 = N3.frac (162229503622997439610650052134165179723939761363045653403135551301310553648794879845942604638841917195820185173695921664915716) (162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P02LogH1 = N3.frac (12315695352237313343040477647136042906178828821938107588226815419380837692556025640001846260697081249) (36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875) := rfl
  have hInt19 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10590677697216570612409 : Int) * (12315695352237313343040477647136042906178828821938107588226815419380837692556025640001846260697081249 : Int) * (162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875 : Int) = (130431560092653491158016006704753828873419314115208749437057709814049150713501155855203993165385732069351037106334760618841 : Int) * 4393686510960550186212025 * 36893636279814282180290943447737661067892225006843975244720136596665174439345116463655953846788671875 := rfl
  have hBridge23 : ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH1) = N3.frac (130431560092653491158016006704753828873419314115208749437057709814049150713501155855203993165385732069351037106334760618841) (162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875 + (130431560092653491158016006704753828873419314115208749437057709814049150713501155855203993165385732069351037106334760618841 : Int) * 1) * (162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875 : Int) = (162229503622997439610650052134165179723939761363045653403135551301310553648794879845942604638841917195820185173695921664915716 : Int) * 1 * 162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH1)) = N3.frac (162229503622997439610650052134165179723939761363045653403135551301310553648794879845942604638841917195820185173695921664915716) (162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (162229503622997439610650052134165179723939761363045653403135551301310553648794879845942604638841917195820185173695921664915716 : Int) * 162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875 = (162229503622997439610650052134165179723939761363045653403135551301310553648794879845942604638841917195820185173695921664915716 : Int) * 162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P02LogY ^ 2) * q11EdgeS001G017082P02LogH1)) = q11EdgeS001G017082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P02LogY ^ 2) 0 5 q11EdgeS001G017082P02LogH1 q11EdgeS001G017082P02LogH0 q11EdgeS001G017082P02LogH1_exact hBridge32
theorem q11EdgeS001G017082P02LogP0_exact : (q11EdgeS001G017082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P02LogP0 := by
  have hBridge1 : q11EdgeS001G017082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082P02LogP1_exact : (q11EdgeS001G017082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P02LogP1 := by
  have hBridge1 : q11EdgeS001G017082P02LogP1 = N3.frac (10590677697216570612409) (4393686510960550186212025) := rfl
  have hBridge2 : q11EdgeS001G017082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt4 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge8 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge10 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10590677697216570612409 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 1 * 4393686510960550186212025 := rfl
  have hBridge15 : (q11EdgeS001G017082P02LogP0 * (q11EdgeS001G017082P02LogY ^ 2)) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10590677697216570612409 : Int) * 4393686510960550186212025 = (10590677697216570612409 : Int) * 4393686510960550186212025 := rfl
  have hBridge19 : (q11EdgeS001G017082P02LogP0 * (q11EdgeS001G017082P02LogY ^ 2)) = q11EdgeS001G017082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P02LogY ^ 2) 0 q11EdgeS001G017082P02LogP0 q11EdgeS001G017082P02LogP1 q11EdgeS001G017082P02LogP0_exact hBridge19
theorem q11EdgeS001G017082P02LogP2_exact : (q11EdgeS001G017082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P02LogP2 := by
  have hBridge1 : q11EdgeS001G017082P02LogP2 = N3.frac (112162454086320482918378158314305209304783281) (19304481156596692891598181144797455902418254600625) := rfl
  have hBridge2 : q11EdgeS001G017082P02LogP1 = N3.frac (10590677697216570612409) (4393686510960550186212025) := rfl
  have hBridge3 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt4 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge8 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge10 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge9.trans hBridge8
  have hInt11 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19304481156596692891598181144797455902418254600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10590677697216570612409 : Int) * (10590677697216570612409 : Int) * (19304481156596692891598181144797455902418254600625 : Int) = (112162454086320482918378158314305209304783281 : Int) * 4393686510960550186212025 * 4393686510960550186212025 := rfl
  have hBridge15 : (q11EdgeS001G017082P02LogP1 * (q11EdgeS001G017082P02LogY ^ 2)) = N3.frac (112162454086320482918378158314305209304783281) (19304481156596692891598181144797455902418254600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19304481156596692891598181144797455902418254600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19304481156596692891598181144797455902418254600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112162454086320482918378158314305209304783281 : Int) * 19304481156596692891598181144797455902418254600625 = (112162454086320482918378158314305209304783281 : Int) * 19304481156596692891598181144797455902418254600625 := rfl
  have hBridge19 : (q11EdgeS001G017082P02LogP1 * (q11EdgeS001G017082P02LogY ^ 2)) = q11EdgeS001G017082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P02LogY ^ 2) 1 q11EdgeS001G017082P02LogP1 q11EdgeS001G017082P02LogP2 q11EdgeS001G017082P02LogP1_exact hBridge19
theorem q11EdgeS001G017082P02LogP3_exact : (q11EdgeS001G017082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P02LogP3 := by
  have hBridge1 : q11EdgeS001G017082P02LogP3 = N3.frac (1187876400957071942608707804206321077542263803789659697299194333929) (84817838458831010038123301937669863227012955173131832962885929897947515625) := rfl
  have hBridge2 : q11EdgeS001G017082P02LogP2 = N3.frac (112162454086320482918378158314305209304783281) (19304481156596692891598181144797455902418254600625) := rfl
  have hBridge3 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt4 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge8 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge10 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge9.trans hBridge8
  have hInt11 : (19304481156596692891598181144797455902418254600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84817838458831010038123301937669863227012955173131832962885929897947515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112162454086320482918378158314305209304783281 : Int) * (10590677697216570612409 : Int) * (84817838458831010038123301937669863227012955173131832962885929897947515625 : Int) = (1187876400957071942608707804206321077542263803789659697299194333929 : Int) * 19304481156596692891598181144797455902418254600625 * 4393686510960550186212025 := rfl
  have hBridge15 : (q11EdgeS001G017082P02LogP2 * (q11EdgeS001G017082P02LogY ^ 2)) = N3.frac (1187876400957071942608707804206321077542263803789659697299194333929) (84817838458831010038123301937669863227012955173131832962885929897947515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84817838458831010038123301937669863227012955173131832962885929897947515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84817838458831010038123301937669863227012955173131832962885929897947515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1187876400957071942608707804206321077542263803789659697299194333929 : Int) * 84817838458831010038123301937669863227012955173131832962885929897947515625 = (1187876400957071942608707804206321077542263803789659697299194333929 : Int) * 84817838458831010038123301937669863227012955173131832962885929897947515625 := rfl
  have hBridge19 : (q11EdgeS001G017082P02LogP2 * (q11EdgeS001G017082P02LogY ^ 2)) = q11EdgeS001G017082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P02LogY ^ 2) 2 q11EdgeS001G017082P02LogP2 q11EdgeS001G017082P02LogP3 q11EdgeS001G017082P02LogP2_exact hBridge19
theorem q11EdgeS001G017082P02LogP4_exact : (q11EdgeS001G017082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P02LogP4 := by
  have hBridge1 : q11EdgeS001G017082P02LogP4 = N3.frac (12580416106665950396631977644327966572560961463637745883973308984076422761714306377124961) (372662992725396789699908519674117788564567929362060356007274107037021964033789055188443978250390625) := rfl
  have hBridge2 : q11EdgeS001G017082P02LogP3 = N3.frac (1187876400957071942608707804206321077542263803789659697299194333929) (84817838458831010038123301937669863227012955173131832962885929897947515625) := rfl
  have hBridge3 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt4 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge8 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge10 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge9.trans hBridge8
  have hInt11 : (84817838458831010038123301937669863227012955173131832962885929897947515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (372662992725396789699908519674117788564567929362060356007274107037021964033789055188443978250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1187876400957071942608707804206321077542263803789659697299194333929 : Int) * (10590677697216570612409 : Int) * (372662992725396789699908519674117788564567929362060356007274107037021964033789055188443978250390625 : Int) = (12580416106665950396631977644327966572560961463637745883973308984076422761714306377124961 : Int) * 84817838458831010038123301937669863227012955173131832962885929897947515625 * 4393686510960550186212025 := rfl
  have hBridge15 : (q11EdgeS001G017082P02LogP3 * (q11EdgeS001G017082P02LogY ^ 2)) = N3.frac (12580416106665950396631977644327966572560961463637745883973308984076422761714306377124961) (372662992725396789699908519674117788564567929362060356007274107037021964033789055188443978250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (372662992725396789699908519674117788564567929362060356007274107037021964033789055188443978250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (372662992725396789699908519674117788564567929362060356007274107037021964033789055188443978250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12580416106665950396631977644327966572560961463637745883973308984076422761714306377124961 : Int) * 372662992725396789699908519674117788564567929362060356007274107037021964033789055188443978250390625 = (12580416106665950396631977644327966572560961463637745883973308984076422761714306377124961 : Int) * 372662992725396789699908519674117788564567929362060356007274107037021964033789055188443978250390625 := rfl
  have hBridge19 : (q11EdgeS001G017082P02LogP3 * (q11EdgeS001G017082P02LogY ^ 2)) = q11EdgeS001G017082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P02LogY ^ 2) 3 q11EdgeS001G017082P02LogP3 q11EdgeS001G017082P02LogP4 q11EdgeS001G017082P02LogP3_exact hBridge19
theorem q11EdgeS001G017082P02LogP5_exact : (q11EdgeS001G017082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P02LogP5 := by
  have hBridge1 : q11EdgeS001G017082P02LogP5 = N3.frac (133235132282571202315499281899373397982807811651689959980415548811968317270922462540804649855485423912490241049) (1637364364271765516358505415428893190859255980292226713673722157489863681798801804950377784299762944078291253904945322265625) := rfl
  have hBridge2 : q11EdgeS001G017082P02LogP4 = N3.frac (12580416106665950396631977644327966572560961463637745883973308984076422761714306377124961) (372662992725396789699908519674117788564567929362060356007274107037021964033789055188443978250390625) := rfl
  have hBridge3 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt4 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge8 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge10 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge9.trans hBridge8
  have hInt11 : (372662992725396789699908519674117788564567929362060356007274107037021964033789055188443978250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1637364364271765516358505415428893190859255980292226713673722157489863681798801804950377784299762944078291253904945322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12580416106665950396631977644327966572560961463637745883973308984076422761714306377124961 : Int) * (10590677697216570612409 : Int) * (1637364364271765516358505415428893190859255980292226713673722157489863681798801804950377784299762944078291253904945322265625 : Int) = (133235132282571202315499281899373397982807811651689959980415548811968317270922462540804649855485423912490241049 : Int) * 372662992725396789699908519674117788564567929362060356007274107037021964033789055188443978250390625 * 4393686510960550186212025 := rfl
  have hBridge15 : (q11EdgeS001G017082P02LogP4 * (q11EdgeS001G017082P02LogY ^ 2)) = N3.frac (133235132282571202315499281899373397982807811651689959980415548811968317270922462540804649855485423912490241049) (1637364364271765516358505415428893190859255980292226713673722157489863681798801804950377784299762944078291253904945322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1637364364271765516358505415428893190859255980292226713673722157489863681798801804950377784299762944078291253904945322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1637364364271765516358505415428893190859255980292226713673722157489863681798801804950377784299762944078291253904945322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133235132282571202315499281899373397982807811651689959980415548811968317270922462540804649855485423912490241049 : Int) * 1637364364271765516358505415428893190859255980292226713673722157489863681798801804950377784299762944078291253904945322265625 = (133235132282571202315499281899373397982807811651689959980415548811968317270922462540804649855485423912490241049 : Int) * 1637364364271765516358505415428893190859255980292226713673722157489863681798801804950377784299762944078291253904945322265625 := rfl
  have hBridge19 : (q11EdgeS001G017082P02LogP4 * (q11EdgeS001G017082P02LogY ^ 2)) = q11EdgeS001G017082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P02LogY ^ 2) 4 q11EdgeS001G017082P02LogP4 q11EdgeS001G017082P02LogP5 q11EdgeS001G017082P02LogP4_exact hBridge19
theorem q11EdgeS001G017082P02LogP6_exact : (q11EdgeS001G017082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P02LogP6 := by
  have hBridge1 : q11EdgeS001G017082P02LogP6 = N3.frac (1411050343950726348370063573553824762605174505811429564546165130027683001444292241507286646939200177309438167212499168481217960577041) (7194065720828352768105727868153143379987311044207085280213110038246231451114208817682398325737170297768681691539610585444847357950022067109619140625) := rfl
  have hBridge2 : q11EdgeS001G017082P02LogP5 = N3.frac (133235132282571202315499281899373397982807811651689959980415548811968317270922462540804649855485423912490241049) (1637364364271765516358505415428893190859255980292226713673722157489863681798801804950377784299762944078291253904945322265625) := rfl
  have hBridge3 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hInt4 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge8 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge10 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge9.trans hBridge8
  have hInt11 : (1637364364271765516358505415428893190859255980292226713673722157489863681798801804950377784299762944078291253904945322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7194065720828352768105727868153143379987311044207085280213110038246231451114208817682398325737170297768681691539610585444847357950022067109619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133235132282571202315499281899373397982807811651689959980415548811968317270922462540804649855485423912490241049 : Int) * (10590677697216570612409 : Int) * (7194065720828352768105727868153143379987311044207085280213110038246231451114208817682398325737170297768681691539610585444847357950022067109619140625 : Int) = (1411050343950726348370063573553824762605174505811429564546165130027683001444292241507286646939200177309438167212499168481217960577041 : Int) * 1637364364271765516358505415428893190859255980292226713673722157489863681798801804950377784299762944078291253904945322265625 * 4393686510960550186212025 := rfl
  have hBridge15 : (q11EdgeS001G017082P02LogP5 * (q11EdgeS001G017082P02LogY ^ 2)) = N3.frac (1411050343950726348370063573553824762605174505811429564546165130027683001444292241507286646939200177309438167212499168481217960577041) (7194065720828352768105727868153143379987311044207085280213110038246231451114208817682398325737170297768681691539610585444847357950022067109619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7194065720828352768105727868153143379987311044207085280213110038246231451114208817682398325737170297768681691539610585444847357950022067109619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7194065720828352768105727868153143379987311044207085280213110038246231451114208817682398325737170297768681691539610585444847357950022067109619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1411050343950726348370063573553824762605174505811429564546165130027683001444292241507286646939200177309438167212499168481217960577041 : Int) * 7194065720828352768105727868153143379987311044207085280213110038246231451114208817682398325737170297768681691539610585444847357950022067109619140625 = (1411050343950726348370063573553824762605174505811429564546165130027683001444292241507286646939200177309438167212499168481217960577041 : Int) * 7194065720828352768105727868153143379987311044207085280213110038246231451114208817682398325737170297768681691539610585444847357950022067109619140625 := rfl
  have hBridge19 : (q11EdgeS001G017082P02LogP5 * (q11EdgeS001G017082P02LogY ^ 2)) = q11EdgeS001G017082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P02LogY ^ 2) 5 q11EdgeS001G017082P02LogP5 q11EdgeS001G017082P02LogP6 q11EdgeS001G017082P02LogP5_exact hBridge19
def q11EdgeS001G017082P02LogPositive : QI := ⟨((1416196345633 : Rat) / 1099511627776), ((1416196345635 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082P02LogPositive_exact : logPos q11EdgeS001G017082P02LogArgument q11EdgeS001G017082P02LogK = q11EdgeS001G017082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082P02LogArgument q11EdgeS001G017082P02LogK q11EdgeS001G017082P02LogDown q11EdgeS001G017082P02LogUp q11EdgeS001G017082P02LogY q11EdgeS001G017082P02LogH0 q11EdgeS001G017082P02LogP6 q11EdgeS001G017082P02LogPositive
    q11EdgeS001G017082P02LogDown_exact q11EdgeS001G017082P02LogUp_exact q11EdgeS001G017082P02LogY_exact q11EdgeS001G017082P02LogH0_exact q11EdgeS001G017082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P02LogDown = N3.frac (996600609429) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082P02LogUp = N3.frac (498300304715) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G017082P02LogY = N3.frac (-102911018347) (2096112237205) := rfl
  have hBridge7 : q11EdgeS001G017082P02LogH0 = N3.frac (162229503622997439610650052134165179723939761363045653403135551301310553648794879845942604638841917195820185173695921664915716) (162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875) := rfl
  have hBridge8 : q11EdgeS001G017082P02LogP6 = N3.frac (1411050343950726348370063573553824762605174505811429564546165130027683001444292241507286646939200177309438167212499168481217960577041) (7194065720828352768105727868153143379987311044207085280213110038246231451114208817682398325737170297768681691539610585444847357950022067109619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (996600609429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996600609428 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2096112237205 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096112237204 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102911018347 : Int) * 1 < (0 : Int) * 2096112237205 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102911018346 rfl
  have hBridge16 : q11EdgeS001G017082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G017082P02LogY) = N3.frac (102911018347) (2096112237205) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102911018347) (2096112237205))
  have hInt18 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102911018347 : Int) * (162229503622997439610650052134165179723939761363045653403135551301310553648794879845942604638841917195820185173695921664915716 : Int) * (339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375 : Int) = (-16695203423770992478905632051775579316098917176755192965168685707297130111695857674265459919496827849371705868123158376257216035484641452 : Int) * 2096112237205 * 162099072062904786119492036127460425895066342048930444653698493591496504498081378690087400645676531463750834136589586904296875 := rfl
  have hBridge22 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogH0) = N3.frac (-16695203423770992478905632051775579316098917176755192965168685707297130111695857674265459919496827849371705868123158376257216035484641452) (339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16695203423770992478905632051775579316098917176755192965168685707297130111695857674265459919496827849371705868123158376257216035484641452 : Int) * (339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375 : Int) = (-33390406847541984957811264103551158632197834353510385930337371414594260223391715348530919838993655698743411736246316752514432070969282904 : Int) * 1 * 339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogH0)) = N3.frac (-33390406847541984957811264103551158632197834353510385930337371414594260223391715348530919838993655698743411736246316752514432070969282904) (339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7194065720828352768105727868153143379987311044207085280213110038246231451114208817682398325737170297768681691539610585444847357950022067109619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15079569192685319486549051811689400641778337977385118182019726401439151321655237834795789917710886363681987400036616865131298805612354197668262424830958251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102911018347 : Int) * (1411050343950726348370063573553824762605174505811429564546165130027683001444292241507286646939200177309438167212499168481217960577041 : Int) * (15079569192685319486549051811689400641778337977385118182019726401439151321655237834795789917710886363681987400036616865131298805612354197668262424830958251953125 : Int) = (145212627834853859701087925963554044136484033084696686039308620424770525979533586364186131057348140840597244322267555775292865665849789057971227 : Int) * 2096112237205 * 7194065720828352768105727868153143379987311044207085280213110038246231451114208817682398325737170297768681691539610585444847357950022067109619140625 := rfl
  have hBridge32 : ((-q11EdgeS001G017082P02LogY) * q11EdgeS001G017082P02LogP6) = N3.frac (145212627834853859701087925963554044136484033084696686039308620424770525979533586364186131057348140840597244322267555775292865665849789057971227) (15079569192685319486549051811689400641778337977385118182019726401439151321655237834795789917710886363681987400036616865131298805612354197668262424830958251953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2096112237205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102911018347 : Int) * (-102911018347 : Int) * (4393686510960550186212025 : Int) = (10590677697216570612409 : Int) * 2096112237205 * 2096112237205 := rfl
  have hBridge37 : (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) = N3.frac (10590677697216570612409) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G017082P02LogY ^ 2) = (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogY) := pow_two q11EdgeS001G017082P02LogY
  have hBridge39 : (q11EdgeS001G017082P02LogY ^ 2) = N3.frac (10590677697216570612409) (4393686510960550186212025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4393686510960550186212025 - (10590677697216570612409 : Int) * 1) * (4393686510960550186212025 : Int) = (4383095833263333615599616 : Int) * 1 * 4393686510960550186212025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G017082P02LogY ^ 2)) = N3.frac (4383095833263333615599616) (4393686510960550186212025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15079569192685319486549051811689400641778337977385118182019726401439151321655237834795789917710886363681987400036616865131298805612354197668262424830958251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4393686510960550186212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15043220933260299158277781494134668583352107166963533548554510756233390989191014059202342054961614620593387849076464549703228551675266265909912875827200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4383095833263333615599616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (145212627834853859701087925963554044136484033084696686039308620424770525979533586364186131057348140840597244322267555775292865665849789057971227 : Int) * 4393686510960550186212025 * (15043220933260299158277781494134668583352107166963533548554510756233390989191014059202342054961614620593387849076464549703228551675266265909912875827200000000000 : Int) = (145212627834853859701087925963554044136484033084696686039308620424770525979533586364186131057348140840597244322267555775292865665849789057971227 : Int) * 15079569192685319486549051811689400641778337977385118182019726401439151321655237834795789917710886363681987400036616865131298805612354197668262424830958251953125 * (4383095833263333615599616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G017082P02LogY) * q11EdgeS001G017082P02LogP6) / ((1 : Rat) - (q11EdgeS001G017082P02LogY ^ 2))) = N3.frac (145212627834853859701087925963554044136484033084696686039308620424770525979533586364186131057348140840597244322267555775292865665849789057971227) (15043220933260299158277781494134668583352107166963533548554510756233390989191014059202342054961614620593387849076464549703228551675266265909912875827200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15043220933260299158277781494134668583352107166963533548554510756233390989191014059202342054961614620593387849076464549703228551675266265909912875827200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7521610466630149579138890747067334291676053583481766774277255378116695494595507029601171027480807310296693924538232274851614275837633132954956437913600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (145212627834853859701087925963554044136484033084696686039308620424770525979533586364186131057348140840597244322267555775292865665849789057971227 : Int) * (7521610466630149579138890747067334291676053583481766774277255378116695494595507029601171027480807310296693924538232274851614275837633132954956437913600000000000 : Int) = (145212627834853859701087925963554044136484033084696686039308620424770525979533586364186131057348140840597244322267555775292865665849789057971227 : Int) * 1 * 15043220933260299158277781494134668583352107166963533548554510756233390989191014059202342054961614620593387849076464549703228551675266265909912875827200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G017082P02LogY) * q11EdgeS001G017082P02LogP6) / ((1 : Rat) - (q11EdgeS001G017082P02LogY ^ 2)))) = N3.frac (145212627834853859701087925963554044136484033084696686039308620424770525979533586364186131057348140840597244322267555775292865665849789057971227) (7521610466630149579138890747067334291676053583481766774277255378116695494595507029601171027480807310296693924538232274851614275837633132954956437913600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G017082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G017082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G017082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G017082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((498300304715 : Int) * 1099511627776 - (996600609429 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G017082P02LogUp - q11EdgeS001G017082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (996600609429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (996600609429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (996600609429 : Int) = (1 : Int) * 1099511627776 * (996600609429 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G017082P02LogUp - q11EdgeS001G017082P02LogDown) / q11EdgeS001G017082P02LogDown) = N3.frac (1) (996600609429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7521610466630149579138890747067334291676053583481766774277255378116695494595507029601171027480807310296693924538232274851614275837633132954956437913600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (49642629079758987222316678930644406325061953650979660710229885495570190264330346395367728781373328247958179901952333014020654220528378677502712490229760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-33390406847541984957811264103551158632197834353510385930337371414594260223391715348530919838993655698743411736246316752514432070969282904 : Int) * 7521610466630149579138890747067334291676053583481766774277255378116695494595507029601171027480807310296693924538232274851614275837633132954956437913600000000000 - (145212627834853859701087925963554044136484033084696686039308620424770525979533586364186131057348140840597244322267555775292865665849789057971227 : Int) * 339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375) * (49642629079758987222316678930644406325061953650979660710229885495570190264330346395367728781373328247958179901952333014020654220528378677502712490229760000000000 : Int) = (-4878445104147626195824565024977119407836282268232213438906904207074020496939355479214732042249636738878501133988996196106512466137294162610130413066418965868927 : Int) * 339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375 * 7521610466630149579138890747067334291676053583481766774277255378116695494595507029601171027480807310296693924538232274851614275837633132954956437913600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P02LogY) * q11EdgeS001G017082P02LogP6) / ((1 : Rat) - (q11EdgeS001G017082P02LogY ^ 2))))) = N3.frac (-4878445104147626195824565024977119407836282268232213438906904207074020496939355479214732042249636738878501133988996196106512466137294162610130413066418965868927) (49642629079758987222316678930644406325061953650979660710229885495570190264330346395367728781373328247958179901952333014020654220528378677502712490229760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G017082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (49642629079758987222316678930644406325061953650979660710229885495570190264330346395367728781373328247958179901952333014020654220528378677502712490229760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2423956498035106797964681588410371402590915705614241245616693627713388196500505195086314881902994543357333003025016260450227256861737240112437133312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4878445104147626195824565024977119407836282268232213438906904207074020496939355479214732042249636738878501133988996196106512466137294162610130413066418965868927 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 49642629079758987222316678930644406325061953650979660710229885495570190264330346395367728781373328247958179901952333014020654220528378677502712490229760000000000) * (2423956498035106797964681588410371402590915705614241245616693627713388196500505195086314881902994543357333003025016260450227256861737240112437133312000000000000000000000 : Int) = (3122111897475027468284332483128875808051976772191234068163233312598019612923035842106148152084561927815422580270555426631924856793605091378964780295305450716877934826333 : Int) * 49642629079758987222316678930644406325061953650979660710229885495570190264330346395367728781373328247958179901952333014020654220528378677502712490229760000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P02LogY) * q11EdgeS001G017082P02LogP6) / ((1 : Rat) - (q11EdgeS001G017082P02LogY ^ 2))))) + ((q11EdgeS001G017082P02LogK : Rat) * L2.lo)) = N3.frac (3122111897475027468284332483128875808051976772191234068163233312598019612923035842106148152084561927815422580270555426631924856793605091378964780295305450716877934826333) (2423956498035106797964681588410371402590915705614241245616693627713388196500505195086314881902994543357333003025016260450227256861737240112437133312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7521610466630149579138890747067334291676053583481766774277255378116695494595507029601171027480807310296693924538232274851614275837633132954956437913600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (248213145398794936111583394653222031625309768254898303551149427477850951321651731976838643906866641239790899509761665070103271102641893387513562451148800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-33390406847541984957811264103551158632197834353510385930337371414594260223391715348530919838993655698743411736246316752514432070969282904 : Int) * 7521610466630149579138890747067334291676053583481766774277255378116695494595507029601171027480807310296693924538232274851614275837633132954956437913600000000000 + (145212627834853859701087925963554044136484033084696686039308620424770525979533586364186131057348140840597244322267555775292865665849789057971227 : Int) * 339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375) * (248213145398794936111583394653222031625309768254898303551149427477850951321651731976838643906866641239790899509761665070103271102641893387513562451148800000000000 : Int) = (-24392225520738121395089388024530856767378297746594154186588337445388823890327829361218945562031483658107855884967685501114437061027789643721518119246017003243653 : Int) * 339777848590629865723830482305311757858009624804079357920499380879610093407410704316229913724392195877247334302731683554872492883740234375 * 7521610466630149579138890747067334291676053583481766774277255378116695494595507029601171027480807310296693924538232274851614275837633132954956437913600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P02LogY) * q11EdgeS001G017082P02LogP6) / ((1 : Rat) - (q11EdgeS001G017082P02LogY ^ 2))))) = N3.frac (-24392225520738121395089388024530856767378297746594154186588337445388823890327829361218945562031483658107855884967685501114437061027789643721518119246017003243653) (248213145398794936111583394653222031625309768254898303551149427477850951321651731976838643906866641239790899509761665070103271102641893387513562451148800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (248213145398794936111583394653222031625309768254898303551149427477850951321651731976838643906866641239790899509761665070103271102641893387513562451148800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996600609429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (248213145398794936111583394653222031625309768254898303551149427477850951321651731976838643906866641239790899509761665070103271102641893387513562451148800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24392225520738121395089388024530856767378297746594154186588337445388823890327829361218945562031483658107855884967685501114437061027789643721518119246017003243653 : Int) * 996600609429 + (1 : Int) * 248213145398794936111583394653222031625309768254898303551149427477850951321651731976838643906866641239790899509761665070103271102641893387513562451148800000000000) * (248213145398794936111583394653222031625309768254898303551149427477850951321651731976838643906866641239790899509761665070103271102641893387513562451148800000000000 : Int) = (-24392225520489061598165314217115437325996030749331746105489798565447324428548002491558557862135413937111475547684203332566868157461931787143699318298817003243653 : Int) * 248213145398794936111583394653222031625309768254898303551149427477850951321651731976838643906866641239790899509761665070103271102641893387513562451148800000000000 * 996600609429 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P02LogY) * q11EdgeS001G017082P02LogP6) / ((1 : Rat) - (q11EdgeS001G017082P02LogY ^ 2))))) + ((q11EdgeS001G017082P02LogUp - q11EdgeS001G017082P02LogDown) / q11EdgeS001G017082P02LogDown)) = N3.frac (-24392225520489061598165314217115437325996030749331746105489798565447324428548002491558557862135413937111475547684203332566868157461931787143699318298817003243653) (248213145398794936111583394653222031625309768254898303551149427477850951321651731976838643906866641239790899509761665070103271102641893387513562451148800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G017082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (248213145398794936111583394653222031625309768254898303551149427477850951321651731976838643906866641239790899509761665070103271102641893387513562451148800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2423956498035106797964681588410371402590915705614241245616693627713388196500505195086314881902994543357333003025016260450227256861737240112437133312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24392225520489061598165314217115437325996030749331746105489798565447324428548002491558557862135413937111475547684203332566868157461931787143699318298817003243653 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 248213145398794936111583394653222031625309768254898303551149427477850951321651731976838643906866641239790899509761665070103271102641893387513562451148800000000000) * (2423956498035106797964681588410371402590915705614241245616693627713388196500505195086314881902994543357333003025016260450227256861737240112437133312000000000000000000000 : Int) = (3122111897477459786462593588583638987596982117710138024728617511879587724868847109288480224855617330366542769822064322437054504960051012824737820229275778967620211436707 : Int) * 248213145398794936111583394653222031625309768254898303551149427477850951321651731976838643906866641239790899509761665070103271102641893387513562451148800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P02LogY) * q11EdgeS001G017082P02LogP6) / ((1 : Rat) - (q11EdgeS001G017082P02LogY ^ 2))))) + ((q11EdgeS001G017082P02LogUp - q11EdgeS001G017082P02LogDown) / q11EdgeS001G017082P02LogDown)) + ((q11EdgeS001G017082P02LogK : Rat) * L2.hi)) = N3.frac (3122111897477459786462593588583638987596982117710138024728617511879587724868847109288480224855617330366542769822064322437054504960051012824737820229275778967620211436707) (2423956498035106797964681588410371402590915705614241245616693627713388196500505195086314881902994543357333003025016260450227256861737240112437133312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2423956498035106797964681588410371402590915705614241245616693627713388196500505195086314881902994543357333003025016260450227256861737240112437133312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1416196345633 : Int) * 2423956498035106797964681588410371402590915705614241245616693627713388196500505195086314881902994543357333003025016260450227256861737240112437133312000000000000000000000 ≤ (3122111897475027468284332483128875808051976772191234068163233312598019612923035842106148152084561927815422580270555426631924856793605091378964780295305450716877934826333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 901083745160514815416511394632858072492026999959702982059054366248607842150991116146255750017319133490657089682652049290122698306259838360656062343804237598636699025408 rfl
  have hInt115 : (3122111897475027468284332483128875808051976772191234068163233312598019612923035842106148152084561927815422580270555426631924856793605091378964780295305450716877934826333 : Int) * 1099511627776 < ((1416196345633 : Int)+1) * 2423956498035106797964681588410371402590915705614241245616693627713388196500505195086314881902994543357333003025016260450227256861737240112437133312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1522872752874591982548170193777513330098888705654538263557639261464780354349514078940059131885675409866675913342364211160104558555477401751781070968195762401363300974591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P02LogY) * q11EdgeS001G017082P02LogP6) / ((1 : Rat) - (q11EdgeS001G017082P02LogY ^ 2))))) + ((q11EdgeS001G017082P02LogK : Rat) * L2.lo))) = N3.frac (1416196345633) 1099511627776 := root129_rdn_cert (1416196345633 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2423956498035106797964681588410371402590915705614241245616693627713388196500505195086314881902994543357333003025016260450227256861737240112437133312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1416196345635 : Int)-1) * 2423956498035106797964681588410371402590915705614241245616693627713388196500505195086314881902994543357333003025016260450227256861737240112437133312000000000000000000000 < (3122111897477459786462593588583638987596982117710138024728617511879587724868847109288480224855617330366542769822064322437054504960051012824737820229275778967620211436707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151489366574431013167686080340661172012507956957844863349685257889156730177672241335153504575427256130537510300113335047024314962665050703786102490483473731005167173631 rfl
  have hInt119 : (3122111897477459786462593588583638987596982117710138024728617511879587724868847109288480224855617330366542769822064322437054504960051012824737820229275778967620211436707 : Int) * 1099511627776 ≤ (1416196345635 : Int) * 2423956498035106797964681588410371402590915705614241245616693627713388196500505195086314881902994543357333003025016260450227256861737240112437133312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1272467131460675784796995508069710230578407748656396382267008369824231466322832953751161377327567287226795492724902925403202941899072189408651030821516526268994832826368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P02LogY) * q11EdgeS001G017082P02LogP6) / ((1 : Rat) - (q11EdgeS001G017082P02LogY ^ 2))))) + ((q11EdgeS001G017082P02LogUp - q11EdgeS001G017082P02LogDown) / q11EdgeS001G017082P02LogDown)) + ((q11EdgeS001G017082P02LogK : Rat) * L2.hi))) = N3.frac (1416196345635) 1099511627776 := root129_rup_cert (1416196345635 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G017082P02LogPositive.lo = N3.frac (1416196345633) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G017082P02LogPositive.hi = N3.frac (1416196345635) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1416196345633 : Int) * 1099511627776 = (1416196345633 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P02LogY) * q11EdgeS001G017082P02LogP6) / ((1 : Rat) - (q11EdgeS001G017082P02LogY ^ 2))))) + ((q11EdgeS001G017082P02LogK : Rat) * L2.lo))) = q11EdgeS001G017082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1416196345635 : Int) * 1099511627776 = (1416196345635 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G017082P02LogY * q11EdgeS001G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P02LogY) * q11EdgeS001G017082P02LogP6) / ((1 : Rat) - (q11EdgeS001G017082P02LogY ^ 2))))) + ((q11EdgeS001G017082P02LogUp - q11EdgeS001G017082P02LogDown) / q11EdgeS001G017082P02LogDown)) + ((q11EdgeS001G017082P02LogK : Rat) * L2.hi))) = q11EdgeS001G017082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G017082P02LogValue : QI := ⟨((1416196345633 : Rat) / 1099511627776), ((1416196345635 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082P02LogValue_exact : logI q11EdgeS001G017082P02LogArgument = q11EdgeS001G017082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082P02LogArgument q11EdgeS001G017082P02LogK q11EdgeS001G017082P02LogPositive q11EdgeS001G017082P02LogValue q11EdgeS001G017082P02LogK_exact q11EdgeS001G017082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P02LogArgument = N3.frac (5687105395125374574315953030096750520948521) (1568591884041326121709456102087488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt7 : (0 : Int) * 1568591884041326121709456102087488025000000 < (5687105395125374574315953030096750520948521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5687105395125374574315953030096750520948520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P02LogPositive.lo = N3.frac (1416196345633) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G017082P02LogPositive.hi = N3.frac (1416196345635) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G017082P02LogValue.lo = N3.frac (1416196345633) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G017082P02LogValue.hi = N3.frac (1416196345635) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1416196345633 : Int) * 1099511627776 = (1416196345633 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G017082P02LogPositive.lo = q11EdgeS001G017082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1416196345635 : Int) * 1099511627776 = (1416196345635 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G017082P02LogPositive.hi = q11EdgeS001G017082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082P02AtanMagnitude : Rat := ((2381417164090145267789 : Rat) / 126323733725000000000)
def q11EdgeS001G017082P02AtanReduced : Rat := ((126323733725000000000 : Rat) / 2381417164090145267789)
def q11EdgeS001G017082P02AtanRatio : Rat := ((126323733725000000000 : Rat) / 2381417164090145267789)
def q11EdgeS001G017082P02AtanDown : Rat := ((29162134251 : Rat) / 549755813888)
def q11EdgeS001G017082P02AtanUp : Rat := ((58324268503 : Rat) / 1099511627776)
def q11EdgeS001G017082P02AtanIndex : Nat := 0
theorem q11EdgeS001G017082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082P02AtanArgument = q11EdgeS001G017082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082P02AtanArgument = N3.frac (2381417164090145267789) (126323733725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (0 : Int) * 126323733725000000000 ≤ (2381417164090145267789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2381417164090145267789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082P02AtanMagnitude = N3.frac (2381417164090145267789) (126323733725000000000) := rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2381417164090145267789 : Int) * 126323733725000000000 = (2381417164090145267789 : Int) * 126323733725000000000 := rfl
  have hBridge11 : q11EdgeS001G017082P02AtanArgument = q11EdgeS001G017082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082P02AtanMagnitude = q11EdgeS001G017082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G017082P02AtanMagnitude = N3.frac (2381417164090145267789) (126323733725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (1 : Int) * 126323733725000000000 < (2381417164090145267789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255093430365145267788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2381417164090145267789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2381417164090145267789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 126323733725000000000 * (2381417164090145267789 : Int) = (126323733725000000000 : Int) * 1 * (2381417164090145267789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082P02AtanMagnitude) = N3.frac (126323733725000000000) (2381417164090145267789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082P02AtanReduced = N3.frac (126323733725000000000) (2381417164090145267789) := rfl
  have hInt14 : (2381417164090145267789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2381417164090145267789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (126323733725000000000 : Int) * 2381417164090145267789 = (126323733725000000000 : Int) * 2381417164090145267789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082P02AtanMagnitude) = q11EdgeS001G017082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082P02AtanIndex_exact : atIdx q11EdgeS001G017082P02AtanReduced = q11EdgeS001G017082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G017082P02AtanReduced = N3.frac (126323733725000000000) (2381417164090145267789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2381417164090145267789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2381417164090145267788 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (126323733725000000000 : Int) * 8 < (1 : Int) * 2381417164090145267789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1370827294290145267788 rfl
  have hBridge13 : q11EdgeS001G017082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082P02AtanIndex]
theorem q11EdgeS001G017082P02AtanRatio_exact : (q11EdgeS001G017082P02AtanReduced - (q11EdgeS001G017082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082P02AtanReduced * ((q11EdgeS001G017082P02AtanIndex : Rat) / 4)) = q11EdgeS001G017082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G017082P02AtanReduced = N3.frac (126323733725000000000) (2381417164090145267789) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2381417164090145267789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2381417164090145267789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((126323733725000000000 : Int) * 1 - (0 : Int) * 2381417164090145267789) * (2381417164090145267789 : Int) = (126323733725000000000 : Int) * 2381417164090145267789 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082P02AtanReduced - ((q11EdgeS001G017082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (126323733725000000000) (2381417164090145267789) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2381417164090145267789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126323733725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2381417164090145267789 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082P02AtanReduced * ((q11EdgeS001G017082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082P02AtanReduced * ((q11EdgeS001G017082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2381417164090145267789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2381417164090145267789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (126323733725000000000 : Int) * 1 * (2381417164090145267789 : Int) = (126323733725000000000 : Int) * 2381417164090145267789 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P02AtanReduced - ((q11EdgeS001G017082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P02AtanReduced * ((q11EdgeS001G017082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (126323733725000000000) (2381417164090145267789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082P02AtanRatio = N3.frac (126323733725000000000) (2381417164090145267789) := rfl
  have hInt35 : (2381417164090145267789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2381417164090145267789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (126323733725000000000 : Int) * 2381417164090145267789 = (126323733725000000000 : Int) * 2381417164090145267789 := rfl
  have hBridge38 : ((q11EdgeS001G017082P02AtanReduced - ((q11EdgeS001G017082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P02AtanReduced * ((q11EdgeS001G017082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082P02AtanDown_exact : rdn q11EdgeS001G017082P02AtanRatio = q11EdgeS001G017082P02AtanDown := by
  have hBridge1 : q11EdgeS001G017082P02AtanRatio = N3.frac (126323733725000000000) (2381417164090145267789) := rfl
  have hInt2 : 0 < (2381417164090145267789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58324268502 : Int) * 2381417164090145267789 ≤ (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1051712814889672117922 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 < ((58324268502 : Int)+1) * 2381417164090145267789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1329704349200473149866 rfl
  have hBridge5 : (rdn q11EdgeS001G017082P02AtanRatio) = N3.frac (58324268502) 1099511627776 := root129_rdn_cert (58324268502 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58324268502 : Int) * 549755813888 = (29162134251 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082P02AtanRatio) = q11EdgeS001G017082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082P02AtanUp_exact : rup q11EdgeS001G017082P02AtanRatio = q11EdgeS001G017082P02AtanUp := by
  have hBridge1 : q11EdgeS001G017082P02AtanRatio = N3.frac (126323733725000000000) (2381417164090145267789) := rfl
  have hInt2 : 0 < (2381417164090145267789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58324268503 : Int)-1) * 2381417164090145267789 < (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1051712814889672117921 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 ≤ (58324268503 : Int) * 2381417164090145267789 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1329704349200473149867 rfl
  have hBridge5 : (rup q11EdgeS001G017082P02AtanRatio) = N3.frac (58324268503) 1099511627776 := root129_rup_cert (58324268503 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P02AtanUp = N3.frac (58324268503) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58324268503 : Int) * 1099511627776 = (58324268503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082P02AtanRatio) = q11EdgeS001G017082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082P02AtanH0 : Rat := ((969956347945224355346859094203232946292336229935538178772867145289699275395837557085919955672854578252655560984653283733 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G017082P02AtanH1 : Rat := ((3206911755535610224745054342610416776935922856912981959975952736442889744514054883434042144536521 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G017082P02AtanH2 : Rat := ((2121474718039404743099784469474112274882504716538492386277655373287403813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G017082P02AtanH3 : Rat := ((1002588431914089976609518294072274551810929254871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G017082P02AtanH4 : Rat := ((3316892133273570104462975 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G017082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P02AtanP1 : Rat := ((850430074073347331001 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G017082P02AtanP2 : Rat := ((723231310888399028267145679112970255662001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G017082P02AtanP3 : Rat := ((615057657290985277700775330554100638461820390832382381724993001 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G017082P02AtanP4 : Rat := ((523063529049352086822002432357434939375019969417416442194075981951695868998755324001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G017082P02AtanP5 : Rat := ((444828955754506958647823959754636892518631639584793159591768900612672056027660934994800447280512346655001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G017082P02AtanP6 : Rat := ((378295921792275095332938875626608637712251806530967111414538994021631433533671363983061397806859986344352742287045613498986001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G017082P02AtanH6_exact : hsum (-q11EdgeS001G017082P02AtanDown ^ 2) 6 0 = q11EdgeS001G017082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29162134251 : Int) * (29162134251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02AtanDown ^ 2) = (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) := pow_two q11EdgeS001G017082P02AtanDown
  have hBridge8 : (q11EdgeS001G017082P02AtanDown ^ 2) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P02AtanDown ^ 2)) = N3.frac (-850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082P02AtanH5_exact : hsum (-q11EdgeS001G017082P02AtanDown ^ 2) 5 1 = q11EdgeS001G017082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29162134251 : Int) * (29162134251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02AtanDown ^ 2) = (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) := pow_two q11EdgeS001G017082P02AtanDown
  have hBridge8 : (q11EdgeS001G017082P02AtanDown ^ 2) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P02AtanDown ^ 2)) = N3.frac (-850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-850430074073347331001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH6)) = q11EdgeS001G017082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P02AtanDown ^ 2) 5 0 q11EdgeS001G017082P02AtanH6 q11EdgeS001G017082P02AtanH5 q11EdgeS001G017082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_66f287393cbfc8ac : q11EdgeS001G017082P02AtanH4 = N3.frac (3316892133273570104462975) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanH4_exact : hsum (-q11EdgeS001G017082P02AtanDown ^ 2) 4 2 = q11EdgeS001G017082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29162134251 : Int) * (29162134251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02AtanDown ^ 2) = (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) := pow_two q11EdgeS001G017082P02AtanDown
  have hBridge8 : (q11EdgeS001G017082P02AtanDown ^ 2) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P02AtanDown ^ 2)) = N3.frac (-850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P02AtanH4 = N3.frac (3316892133273570104462975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_66f287393cbfc8ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-850430074073347331001 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-850430074073347331001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH5) = N3.frac (-850430074073347331001) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-850430074073347331001 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316892133273570104462975 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH5)) = N3.frac (3316892133273570104462975) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316892133273570104462975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316892133273570104462975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH5)) = q11EdgeS001G017082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P02AtanDown ^ 2) 4 1 q11EdgeS001G017082P02AtanH5 q11EdgeS001G017082P02AtanH4 q11EdgeS001G017082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0f58c20013603417 : q11EdgeS001G017082P02AtanH3 = N3.frac (1002588431914089976609518294072274551810929254871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanH3_exact : hsum (-q11EdgeS001G017082P02AtanDown ^ 2) 3 3 = q11EdgeS001G017082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29162134251 : Int) * (29162134251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02AtanDown ^ 2) = (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) := pow_two q11EdgeS001G017082P02AtanDown
  have hBridge8 : (q11EdgeS001G017082P02AtanDown ^ 2) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P02AtanDown ^ 2)) = N3.frac (-850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P02AtanH3 = N3.frac (1002588431914089976609518294072274551810929254871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0f58c20013603417
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P02AtanH4 = N3.frac (3316892133273570104462975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_66f287393cbfc8ac
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-850430074073347331001 : Int) * (3316892133273570104462975 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-313420535843682807930718345738574886074909775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH4) = N3.frac (-313420535843682807930718345738574886074909775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-313420535843682807930718345738574886074909775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002588431914089976609518294072274551810929254871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH4)) = N3.frac (1002588431914089976609518294072274551810929254871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002588431914089976609518294072274551810929254871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002588431914089976609518294072274551810929254871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH4)) = q11EdgeS001G017082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P02AtanDown ^ 2) 3 2 q11EdgeS001G017082P02AtanH4 q11EdgeS001G017082P02AtanH3 q11EdgeS001G017082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bbf216a2907260be : q11EdgeS001G017082P02AtanH2 = N3.frac (2121474718039404743099784469474112274882504716538492386277655373287403813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanH2_exact : hsum (-q11EdgeS001G017082P02AtanDown ^ 2) 2 4 = q11EdgeS001G017082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29162134251 : Int) * (29162134251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02AtanDown ^ 2) = (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) := pow_two q11EdgeS001G017082P02AtanDown
  have hBridge8 : (q11EdgeS001G017082P02AtanDown ^ 2) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P02AtanDown ^ 2)) = N3.frac (-850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P02AtanH2 = N3.frac (2121474718039404743099784469474112274882504716538492386277655373287403813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bbf216a2907260be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P02AtanH3 = N3.frac (1002588431914089976609518294072274551810929254871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0f58c20013603417
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-850430074073347331001 : Int) * (1002588431914089976609518294072274551810929254871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-852631354417780686024067221442312894487369377997334542480417528555871 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH3) = N3.frac (-852631354417780686024067221442312894487369377997334542480417528555871) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-852631354417780686024067221442312894487369377997334542480417528555871 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121474718039404743099784469474112274882504716538492386277655373287403813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH3)) = N3.frac (2121474718039404743099784469474112274882504716538492386277655373287403813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121474718039404743099784469474112274882504716538492386277655373287403813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121474718039404743099784469474112274882504716538492386277655373287403813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH3)) = q11EdgeS001G017082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P02AtanDown ^ 2) 2 3 q11EdgeS001G017082P02AtanH3 q11EdgeS001G017082P02AtanH2 q11EdgeS001G017082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_834861c5f7fd5428 : q11EdgeS001G017082P02AtanH1 = N3.frac (3206911755535610224745054342610416776935922856912981959975952736442889744514054883434042144536521) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanH1_exact : hsum (-q11EdgeS001G017082P02AtanDown ^ 2) 1 5 = q11EdgeS001G017082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29162134251 : Int) * (29162134251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02AtanDown ^ 2) = (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) := pow_two q11EdgeS001G017082P02AtanDown
  have hBridge8 : (q11EdgeS001G017082P02AtanDown ^ 2) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P02AtanDown ^ 2)) = N3.frac (-850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P02AtanH1 = N3.frac (3206911755535610224745054342610416776935922856912981959975952736442889744514054883434042144536521) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_834861c5f7fd5428
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P02AtanH2 = N3.frac (2121474718039404743099784469474112274882504716538492386277655373287403813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bbf216a2907260be
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-850430074073347331001 : Int) * (2121474718039404743099784469474112274882504716538492386277655373287403813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1804165901606984618944590061212069305266913720817623275738435523665129986912189582976060506813 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH2) = N3.frac (-1804165901606984618944590061212069305266913720817623275738435523665129986912189582976060506813) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1804165901606984618944590061212069305266913720817623275738435523665129986912189582976060506813 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3206911755535610224745054342610416776935922856912981959975952736442889744514054883434042144536521 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH2)) = N3.frac (3206911755535610224745054342610416776935922856912981959975952736442889744514054883434042144536521) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3206911755535610224745054342610416776935922856912981959975952736442889744514054883434042144536521 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3206911755535610224745054342610416776935922856912981959975952736442889744514054883434042144536521 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH2)) = q11EdgeS001G017082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P02AtanDown ^ 2) 1 4 q11EdgeS001G017082P02AtanH2 q11EdgeS001G017082P02AtanH1 q11EdgeS001G017082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_87bca5773dfb3a71 : q11EdgeS001G017082P02AtanH0 = N3.frac (969956347945224355346859094203232946292336229935538178772867145289699275395837557085919955672854578252655560984653283733) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanH0_exact : hsum (-q11EdgeS001G017082P02AtanDown ^ 2) 0 6 = q11EdgeS001G017082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29162134251 : Int) * (29162134251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P02AtanDown ^ 2) = (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) := pow_two q11EdgeS001G017082P02AtanDown
  have hBridge8 : (q11EdgeS001G017082P02AtanDown ^ 2) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P02AtanDown ^ 2)) = N3.frac (-850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P02AtanH0 = N3.frac (969956347945224355346859094203232946292336229935538178772867145289699275395837557085919955672854578252655560984653283733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_87bca5773dfb3a71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P02AtanH1 = N3.frac (3206911755535610224745054342610416776935922856912981959975952736442889744514054883434042144536521) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_834861c5f7fd5428
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-850430074073347331001 : Int) * (3206911755535610224745054342610416776935922856912981959975952736442889744514054883434042144536521 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-909084733935612443696453864305697864828545688730427125378804190915309053853712379327564847509743136819752696506662507 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH1) = N3.frac (-909084733935612443696453864305697864828545688730427125378804190915309053853712379327564847509743136819752696506662507) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-909084733935612443696453864305697864828545688730427125378804190915309053853712379327564847509743136819752696506662507 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969956347945224355346859094203232946292336229935538178772867145289699275395837557085919955672854578252655560984653283733 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH1)) = N3.frac (969956347945224355346859094203232946292336229935538178772867145289699275395837557085919955672854578252655560984653283733) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969956347945224355346859094203232946292336229935538178772867145289699275395837557085919955672854578252655560984653283733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969956347945224355346859094203232946292336229935538178772867145289699275395837557085919955672854578252655560984653283733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P02AtanDown ^ 2)) * q11EdgeS001G017082P02AtanH1)) = q11EdgeS001G017082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P02AtanDown ^ 2) 0 5 q11EdgeS001G017082P02AtanH1 q11EdgeS001G017082P02AtanH0 q11EdgeS001G017082P02AtanH1_exact hBridge33
theorem q11EdgeS001G017082P02AtanP0_exact : (q11EdgeS001G017082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G017082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf504492b59535c7 : q11EdgeS001G017082P02AtanP1 = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanP1_exact : (q11EdgeS001G017082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G017082P02AtanP1 = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf504492b59535c7
  have hBridge2 : q11EdgeS001G017082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29162134251 : Int) * (29162134251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P02AtanDown ^ 2) = (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) := pow_two q11EdgeS001G017082P02AtanDown
  have hBridge10 : (q11EdgeS001G017082P02AtanDown ^ 2) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (850430074073347331001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P02AtanP0 * (q11EdgeS001G017082P02AtanDown ^ 2)) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (850430074073347331001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (850430074073347331001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P02AtanP0 * (q11EdgeS001G017082P02AtanDown ^ 2)) = q11EdgeS001G017082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P02AtanDown ^ 2) 0 q11EdgeS001G017082P02AtanP0 q11EdgeS001G017082P02AtanP1 q11EdgeS001G017082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ec4b6d0c84c5cb1b : q11EdgeS001G017082P02AtanP2 = N3.frac (723231310888399028267145679112970255662001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanP2_exact : (q11EdgeS001G017082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G017082P02AtanP2 = N3.frac (723231310888399028267145679112970255662001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec4b6d0c84c5cb1b
  have hBridge2 : q11EdgeS001G017082P02AtanP1 = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf504492b59535c7
  have hBridge3 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29162134251 : Int) * (29162134251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P02AtanDown ^ 2) = (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) := pow_two q11EdgeS001G017082P02AtanDown
  have hBridge10 : (q11EdgeS001G017082P02AtanDown ^ 2) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (850430074073347331001 : Int) * (850430074073347331001 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (723231310888399028267145679112970255662001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P02AtanP1 * (q11EdgeS001G017082P02AtanDown ^ 2)) = N3.frac (723231310888399028267145679112970255662001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (723231310888399028267145679112970255662001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (723231310888399028267145679112970255662001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P02AtanP1 * (q11EdgeS001G017082P02AtanDown ^ 2)) = q11EdgeS001G017082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P02AtanDown ^ 2) 1 q11EdgeS001G017082P02AtanP1 q11EdgeS001G017082P02AtanP2 q11EdgeS001G017082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8194be763eb23e6 : q11EdgeS001G017082P02AtanP3 = N3.frac (615057657290985277700775330554100638461820390832382381724993001) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanP3_exact : (q11EdgeS001G017082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G017082P02AtanP3 = N3.frac (615057657290985277700775330554100638461820390832382381724993001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f8194be763eb23e6
  have hBridge2 : q11EdgeS001G017082P02AtanP2 = N3.frac (723231310888399028267145679112970255662001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec4b6d0c84c5cb1b
  have hBridge3 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29162134251 : Int) * (29162134251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P02AtanDown ^ 2) = (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) := pow_two q11EdgeS001G017082P02AtanDown
  have hBridge10 : (q11EdgeS001G017082P02AtanDown ^ 2) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (723231310888399028267145679112970255662001 : Int) * (850430074073347331001 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (615057657290985277700775330554100638461820390832382381724993001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P02AtanP2 * (q11EdgeS001G017082P02AtanDown ^ 2)) = N3.frac (615057657290985277700775330554100638461820390832382381724993001) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (615057657290985277700775330554100638461820390832382381724993001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (615057657290985277700775330554100638461820390832382381724993001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P02AtanP2 * (q11EdgeS001G017082P02AtanDown ^ 2)) = q11EdgeS001G017082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P02AtanDown ^ 2) 2 q11EdgeS001G017082P02AtanP2 q11EdgeS001G017082P02AtanP3 q11EdgeS001G017082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3eac9ad787d94d38 : q11EdgeS001G017082P02AtanP4 = N3.frac (523063529049352086822002432357434939375019969417416442194075981951695868998755324001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanP4_exact : (q11EdgeS001G017082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G017082P02AtanP4 = N3.frac (523063529049352086822002432357434939375019969417416442194075981951695868998755324001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3eac9ad787d94d38
  have hBridge2 : q11EdgeS001G017082P02AtanP3 = N3.frac (615057657290985277700775330554100638461820390832382381724993001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f8194be763eb23e6
  have hBridge3 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29162134251 : Int) * (29162134251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P02AtanDown ^ 2) = (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) := pow_two q11EdgeS001G017082P02AtanDown
  have hBridge10 : (q11EdgeS001G017082P02AtanDown ^ 2) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (615057657290985277700775330554100638461820390832382381724993001 : Int) * (850430074073347331001 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (523063529049352086822002432357434939375019969417416442194075981951695868998755324001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P02AtanP3 * (q11EdgeS001G017082P02AtanDown ^ 2)) = N3.frac (523063529049352086822002432357434939375019969417416442194075981951695868998755324001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (523063529049352086822002432357434939375019969417416442194075981951695868998755324001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (523063529049352086822002432357434939375019969417416442194075981951695868998755324001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P02AtanP3 * (q11EdgeS001G017082P02AtanDown ^ 2)) = q11EdgeS001G017082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P02AtanDown ^ 2) 3 q11EdgeS001G017082P02AtanP3 q11EdgeS001G017082P02AtanP4 q11EdgeS001G017082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8502f2671986e8be : q11EdgeS001G017082P02AtanP5 = N3.frac (444828955754506958647823959754636892518631639584793159591768900612672056027660934994800447280512346655001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanP5_exact : (q11EdgeS001G017082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G017082P02AtanP5 = N3.frac (444828955754506958647823959754636892518631639584793159591768900612672056027660934994800447280512346655001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8502f2671986e8be
  have hBridge2 : q11EdgeS001G017082P02AtanP4 = N3.frac (523063529049352086822002432357434939375019969417416442194075981951695868998755324001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3eac9ad787d94d38
  have hBridge3 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29162134251 : Int) * (29162134251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P02AtanDown ^ 2) = (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) := pow_two q11EdgeS001G017082P02AtanDown
  have hBridge10 : (q11EdgeS001G017082P02AtanDown ^ 2) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (523063529049352086822002432357434939375019969417416442194075981951695868998755324001 : Int) * (850430074073347331001 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (444828955754506958647823959754636892518631639584793159591768900612672056027660934994800447280512346655001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P02AtanP4 * (q11EdgeS001G017082P02AtanDown ^ 2)) = N3.frac (444828955754506958647823959754636892518631639584793159591768900612672056027660934994800447280512346655001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (444828955754506958647823959754636892518631639584793159591768900612672056027660934994800447280512346655001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (444828955754506958647823959754636892518631639584793159591768900612672056027660934994800447280512346655001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P02AtanP4 * (q11EdgeS001G017082P02AtanDown ^ 2)) = q11EdgeS001G017082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P02AtanDown ^ 2) 4 q11EdgeS001G017082P02AtanP4 q11EdgeS001G017082P02AtanP5 q11EdgeS001G017082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad8c5f72443c600d : q11EdgeS001G017082P02AtanP6 = N3.frac (378295921792275095332938875626608637712251806530967111414538994021631433533671363983061397806859986344352742287045613498986001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanP6_exact : (q11EdgeS001G017082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G017082P02AtanP6 = N3.frac (378295921792275095332938875626608637712251806530967111414538994021631433533671363983061397806859986344352742287045613498986001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ad8c5f72443c600d
  have hBridge2 : q11EdgeS001G017082P02AtanP5 = N3.frac (444828955754506958647823959754636892518631639584793159591768900612672056027660934994800447280512346655001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8502f2671986e8be
  have hBridge3 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29162134251 : Int) * (29162134251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (850430074073347331001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P02AtanDown ^ 2) = (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanDown) := pow_two q11EdgeS001G017082P02AtanDown
  have hBridge10 : (q11EdgeS001G017082P02AtanDown ^ 2) = N3.frac (850430074073347331001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (444828955754506958647823959754636892518631639584793159591768900612672056027660934994800447280512346655001 : Int) * (850430074073347331001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (378295921792275095332938875626608637712251806530967111414538994021631433533671363983061397806859986344352742287045613498986001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P02AtanP5 * (q11EdgeS001G017082P02AtanDown ^ 2)) = N3.frac (378295921792275095332938875626608637712251806530967111414538994021631433533671363983061397806859986344352742287045613498986001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (378295921792275095332938875626608637712251806530967111414538994021631433533671363983061397806859986344352742287045613498986001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (378295921792275095332938875626608637712251806530967111414538994021631433533671363983061397806859986344352742287045613498986001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P02AtanP5 * (q11EdgeS001G017082P02AtanDown ^ 2)) = q11EdgeS001G017082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P02AtanDown ^ 2) 5 q11EdgeS001G017082P02AtanP5 q11EdgeS001G017082P02AtanP6 q11EdgeS001G017082P02AtanP5_exact hBridge19
def q11EdgeS001G017082P02AtanSeries : QI := ⟨((111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141 : Rat) / (5005 * 2 ^ 507)), ((111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G017082P02AtanShifted : QI := ⟨((111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141 : Rat) / (5005 * 2 ^ 507)), ((111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G017082P02AtanPositive : QI := ⟨((60709495533685044480633239024047937242227938463342355697944199856688444561101508758143711798011425871335186063801046158302667041493864960268502737697982684336049180045969 : Rat) / (95462799072265625 * 2 ^ 507)), ((60709495533721422921005398802460495007694230758648340169060242222570523645538982434814085637056200402918238570826126282534802005447021734683015296729351664763379615599983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G017082P02AtanValue : QI := ⟨((834419585249 : Rat) / 549755813888), ((417209792625 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_24db0502ae7b738c : q11EdgeS001G017082P02AtanSeries.lo = N3.frac (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dfeab3e2d823c98b : q11EdgeS001G017082P02AtanSeries.hi = N3.frac (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanSeries_exact : atser q11EdgeS001G017082P02AtanRatio = q11EdgeS001G017082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082P02AtanRatio q11EdgeS001G017082P02AtanDown q11EdgeS001G017082P02AtanUp q11EdgeS001G017082P02AtanH0 q11EdgeS001G017082P02AtanP6 q11EdgeS001G017082P02AtanSeries
    q11EdgeS001G017082P02AtanDown_exact q11EdgeS001G017082P02AtanUp_exact q11EdgeS001G017082P02AtanH0_exact q11EdgeS001G017082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P02AtanDown = N3.frac (29162134251) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G017082P02AtanUp = N3.frac (58324268503) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082P02AtanH0 = N3.frac (969956347945224355346859094203232946292336229935538178772867145289699275395837557085919955672854578252655560984653283733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_87bca5773dfb3a71
  have hBridge7 : q11EdgeS001G017082P02AtanP6 = N3.frac (378295921792275095332938875626608637712251806530967111414538994021631433533671363983061397806859986344352742287045613498986001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ad8c5f72443c600d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (29162134251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29162134251 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (29162134251 : Int) * (969956347945224355346859094203232946292336229935538178772867145289699275395837557085919955672854578252655560984653283733 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (28285997236388300644940034576334935058003381829811369445310390127125332556510836006327474089171754247403926466696176810909740438983 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanH0) = N3.frac (28285997236388300644940034576334935058003381829811369445310390127125332556510836006327474089171754247403926466696176810909740438983) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29162134251 : Int) * (378295921792275095332938875626608637712251806530967111414538994021631433533671363983061397806859986344352742287045613498986001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11031916457912122864822987033400152840800908689573341491936460656933302262750507645388322572819367890534041386274828959018087613531620251 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanP6) = N3.frac (11031916457912122864822987033400152840800908689573341491936460656933302262750507645388322572819367890534041386274828959018087613531620251) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11031916457912122864822987033400152840800908689573341491936460656933302262750507645388322572819367890534041386274828959018087613531620251 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (11031916457912122864822987033400152840800908689573341491936460656933302262750507645388322572819367890534041386274828959018087613531620251 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanP6) / (13 : Rat)) = N3.frac (11031916457912122864822987033400152840800908689573341491936460656933302262750507645388322572819367890534041386274828959018087613531620251) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((28285997236388300644940034576334935058003381829811369445310390127125332556510836006327474089171754247403926466696176810909740438983 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (11031916457912122864822987033400152840800908689573341491936460656933302262750507645388322572819367890534041386274828959018087613531620251 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanH0) - ((q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanP6) / (13 : Rat))) = N3.frac (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((28285997236388300644940034576334935058003381829811369445310390127125332556510836006327474089171754247403926466696176810909740438983 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (11031916457912122864822987033400152840800908689573341491936460656933302262750507645388322572819367890534041386274828959018087613531620251 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (111135935276008056060408682838407840766735201781847755309494564461424841301559839730438168719315088565684762923773020137314004251530117086823406761087888411 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanH0) + ((q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanP6) / (13 : Rat))) = N3.frac (111135935276008056060408682838407840766735201781847755309494564461424841301559839730438168719315088565684762923773020137314004251530117086823406761087888411) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58324268503 : Int) * 549755813888 - (29162134251 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G017082P02AtanUp - q11EdgeS001G017082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((111135935276008056060408682838407840766735201781847755309494564461424841301559839730438168719315088565684762923773020137314004251530117086823406761087888411 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanH0) + ((q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P02AtanUp - q11EdgeS001G017082P02AtanDown)) = N3.frac (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082P02AtanSeries.lo = N3.frac (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24db0502ae7b738c
  have hBridge52 : q11EdgeS001G017082P02AtanSeries.hi = N3.frac (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfeab3e2d823c98b
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanH0) - ((q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanP6) / (13 : Rat))) = q11EdgeS001G017082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanH0) + ((q11EdgeS001G017082P02AtanDown * q11EdgeS001G017082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P02AtanUp - q11EdgeS001G017082P02AtanDown)) = q11EdgeS001G017082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_633c844dd58bc1f2 : q11EdgeS001G017082P02AtanShifted.lo = N3.frac (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_848b2710ac1fcb92 : q11EdgeS001G017082P02AtanShifted.hi = N3.frac (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanShifted_exact : atanS q11EdgeS001G017082P02AtanReduced = q11EdgeS001G017082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082P02AtanReduced q11EdgeS001G017082P02AtanRatio q11EdgeS001G017082P02AtanIndex q11EdgeS001G017082P02AtanSeries q11EdgeS001G017082P02AtanShifted
    q11EdgeS001G017082P02AtanIndex_exact q11EdgeS001G017082P02AtanRatio_exact q11EdgeS001G017082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P02AtanSeries.lo = N3.frac (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24db0502ae7b738c
  have hBridge5 : q11EdgeS001G017082P02AtanSeries.hi = N3.frac (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfeab3e2d823c98b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082P02AtanSeries.lo) = N3.frac (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082P02AtanSeries.hi) = N3.frac (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082P02AtanShifted.lo = N3.frac (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_633c844dd58bc1f2
  have hBridge17 : q11EdgeS001G017082P02AtanShifted.hi = N3.frac (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_848b2710ac1fcb92
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082P02AtanSeries.lo) = q11EdgeS001G017082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082P02AtanSeries.hi) = q11EdgeS001G017082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f3ddc77f65c1508b : q11EdgeS001G017082P02AtanPositive.lo = N3.frac (60709495533685044480633239024047937242227938463342355697944199856688444561101508758143711798011425871335186063801046158302667041493864960268502737697982684336049180045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c02be031e64fb553 : q11EdgeS001G017082P02AtanPositive.hi = N3.frac (60709495533721422921005398802460495007694230758648340169060242222570523645538982434814085637056200402918238570826126282534802005447021734683015296729351664763379615599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G017082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P02AtanPositive_exact : atanP q11EdgeS001G017082P02AtanMagnitude = q11EdgeS001G017082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082P02AtanMagnitude q11EdgeS001G017082P02AtanReduced q11EdgeS001G017082P02AtanShifted q11EdgeS001G017082P02AtanPositive
    q11EdgeS001G017082P02AtanReduced_exact q11EdgeS001G017082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P02AtanMagnitude = N3.frac (2381417164090145267789) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (1 : Int) * 126323733725000000000 < (2381417164090145267789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255093430365145267788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082P02AtanShifted.lo = N3.frac (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_633c844dd58bc1f2
  have hBridge24 : q11EdgeS001G017082P02AtanShifted.hi = N3.frac (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_848b2710ac1fcb92
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (111135935277915325529931576041296621789088082318990300927663287680425095278967674880925586557291423043935834373437929047258174191421684117862815680516353051 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60709495533685044480633239024047937242227938463342355697944199856688444561101508758143711798011425871335186063801046158302667041493864960268502737697982684336049180045969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P02AtanShifted.hi) = N3.frac (60709495533685044480633239024047937242227938463342355697944199856688444561101508758143711798011425871335186063801046158302667041493864960268502737697982684336049180045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (111135935276008047565833010246073234853035186063730067892794873489951892510485133891795426401424201616676381852859744426102136819911818642895944341740295141 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60709495533721422921005398802460495007694230758648340169060242222570523645538982434814085637056200402918238570826126282534802005447021734683015296729351664763379615599983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P02AtanShifted.lo) = N3.frac (60709495533721422921005398802460495007694230758648340169060242222570523645538982434814085637056200402918238570826126282534802005447021734683015296729351664763379615599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082P02AtanPositive.lo = N3.frac (60709495533685044480633239024047937242227938463342355697944199856688444561101508758143711798011425871335186063801046158302667041493864960268502737697982684336049180045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3ddc77f65c1508b
  have hBridge46 : q11EdgeS001G017082P02AtanPositive.hi = N3.frac (60709495533721422921005398802460495007694230758648340169060242222570523645538982434814085637056200402918238570826126282534802005447021734683015296729351664763379615599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c02be031e64fb553
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60709495533685044480633239024047937242227938463342355697944199856688444561101508758143711798011425871335186063801046158302667041493864960268502737697982684336049180045969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60709495533685044480633239024047937242227938463342355697944199856688444561101508758143711798011425871335186063801046158302667041493864960268502737697982684336049180045969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P02AtanShifted.hi) = q11EdgeS001G017082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60709495533721422921005398802460495007694230758648340169060242222570523645538982434814085637056200402918238570826126282534802005447021734683015296729351664763379615599983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60709495533721422921005398802460495007694230758648340169060242222570523645538982434814085637056200402918238570826126282534802005447021734683015296729351664763379615599983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P02AtanShifted.lo) = q11EdgeS001G017082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082P02AtanValue_exact : atanI q11EdgeS001G017082P02AtanArgument = q11EdgeS001G017082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082P02AtanArgument q11EdgeS001G017082P02AtanMagnitude q11EdgeS001G017082P02AtanPositive q11EdgeS001G017082P02AtanValue
    q11EdgeS001G017082P02AtanMagnitude_exact q11EdgeS001G017082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P02AtanArgument = N3.frac (2381417164090145267789) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (0 : Int) * 126323733725000000000 ≤ (2381417164090145267789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2381417164090145267789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P02AtanPositive.lo = N3.frac (60709495533685044480633239024047937242227938463342355697944199856688444561101508758143711798011425871335186063801046158302667041493864960268502737697982684336049180045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3ddc77f65c1508b
  have hBridge10 : q11EdgeS001G017082P02AtanPositive.hi = N3.frac (60709495533721422921005398802460495007694230758648340169060242222570523645538982434814085637056200402918238570826126282534802005447021734683015296729351664763379615599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c02be031e64fb553
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1668839170498 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60709495533685044480633239024047937242227938463342355697944199856688444561101508758143711798011425871335186063801046158302667041493864960268502737697982684336049180045969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36089375726359773451574370410758280274342131788480510694109267513403449322723207575570898161054678187598788053007086699712293250349510518810688157497011749133473697234944 rfl
  have hInt13 : (60709495533685044480633239024047937242227938463342355697944199856688444561101508758143711798011425871335186063801046158302667041493864960268502737697982684336049180045969 : Int) * 1099511627776 < ((1668839170498 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3908964099128971810671758575135600967953506493857231667618938778884513692426685361906559876277231740477842450065272078122502572434074423161746609555788250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G017082P02AtanPositive.lo) = N3.frac (1668839170498) 1099511627776 := root129_rdn_cert (1668839170498 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1668839170500 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60709495533721422921005398802460495007694230758648340169060242222570523645538982434814085637056200402918238570826126282534802005447021734683015296729351664763379615599983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36089554090416581384475095412336680303336763337120965430364001418125917836567570200659710291512752393545680201233744225735986277788258715014050905771783023354471207927807 rfl
  have hInt17 : (60709495533721422921005398802460495007694230758648340169060242222570523645538982434814085637056200402918238570826126282534802005447021734683015296729351664763379615599983 : Int) * 1099511627776 ≤ (1668839170500 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3908785735072163877771033573557200938958874945216776931364204874162045178582322736817747745819157534530950301838614552098809544995326226958383861281016976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G017082P02AtanPositive.hi) = N3.frac (1668839170500) 1099511627776 := root129_rup_cert (1668839170500 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082P02AtanValue.lo = N3.frac (834419585249) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G017082P02AtanValue.hi = N3.frac (417209792625) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668839170498 : Int) * 549755813888 = (834419585249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082P02AtanPositive.lo) = q11EdgeS001G017082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668839170500 : Int) * 274877906944 = (417209792625 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082P02AtanPositive.hi) = q11EdgeS001G017082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082P02 : EV := ⟨⟨((-143980541937 : Rat) / 274877906944), ((-575922167745 : Rat) / 1099511627776)⟩, ⟨((1416196345633 : Rat) / 2199023255552), ((1416196345635 : Rat) / 2199023255552)⟩, ⟨((834419585249 : Rat) / 549755813888), ((417209792625 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G017082P02AtU_exact : edge q11EdgeS001G017082P02U q11EdgeS001G017082Y = q11EdgeS001G017082P02 := by
  refine q11Edge082_exact q11EdgeS001G017082P02U q11EdgeS001G017082Y q11EdgeS001G017082P02LogArgument q11EdgeS001G017082P02AtanArgument q11EdgeS001G017082P02LogValue q11EdgeS001G017082P02AtanValue q11EdgeS001G017082P02
    q11EdgeS001G017082P02LogArgument_exact q11EdgeS001G017082P02AtanArgument_exact q11EdgeS001G017082P02LogValue_exact q11EdgeS001G017082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P02U = N3.frac (2381417164090145267789) (1252434383128044805000) := rfl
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
  have hInt18 : (0 : Int) * 1252434383128044805000 ≤ (2381417164090145267789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2381417164090145267789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082P02LogValue.lo = N3.frac (1416196345633) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G017082P02LogValue.hi = N3.frac (1416196345635) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1416196345633 : Int) * (2199023255552 : Int) = (1416196345633 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.lo) = N3.frac (1416196345633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1416196345635 : Int) * (2199023255552 : Int) = (1416196345635 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.hi) = N3.frac (1416196345635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082P02AtanValue.lo = N3.frac (834419585249) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G017082P02AtanValue.hi = N3.frac (417209792625) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1416196345633 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782826909919 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.lo) - (1 : Rat)) = N3.frac (-782826909919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2381417164090145267789 : Int) * (-782826909919 : Int) * (2754132334551493948363621007360000 : Int) = (-1864237439792756591143083635299091 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1864237439792756591143083635299091) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (834419585249 : Int) * (2151665886368354647159078912 : Int) = (329396867193498793195390625 : Int) * 250486876625608961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082P02AtanValue.lo) = N3.frac (329396867193498793195390625) (2151665886368354647159078912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1864237439792756591143083635299091 : Int) * 2151665886368354647159078912 + (329396867193498793195390625 : Int) * 2754132334551493948363621007360000) * (2754132334551493948363621007360000 : Int) = (-1442609449785078135852983635299091 : Int) * 2754132334551493948363621007360000 * 2151665886368354647159078912 := rfl
  have hBridge57 : ((q11EdgeS001G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P02AtanValue.lo)) = N3.frac (-1442609449785078135852983635299091) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1416196345635 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782826909917 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.hi) - (1 : Rat)) = N3.frac (-782826909917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (211856333427037996027970846720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2381417164090145267789 : Int) * (-782826909917 : Int) * (211856333427037996027970846720000 : Int) = (-143402879983691827447300257289501 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.hi) - (1 : Rat))) = N3.frac (-143402879983691827447300257289501) (211856333427037996027970846720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075832943184177323579539456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (417209792625 : Int) * (1075832943184177323579539456 : Int) = (164698433596946777431640625 : Int) * 250486876625608961 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082P02AtanValue.hi) = N3.frac (164698433596946777431640625) (1075832943184177323579539456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (211856333427037996027970846720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075832943184177323579539456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-143402879983691827447300257289501 : Int) * 1075832943184177323579539456 + (164698433596946777431640625 : Int) * 211856333427037996027970846720000) * (2754132334551493948363621007360000 : Int) = (-1442609449779810006589903344763513 : Int) * 211856333427037996027970846720000 * 1075832943184177323579539456 := rfl
  have hBridge77 : ((q11EdgeS001G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P02AtanValue.hi)) = N3.frac (-1442609449779810006589903344763513) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2754132334551493948363621007360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-575922167748 : Int) * 2754132334551493948363621007360000 ≤ (-1442609449785078135852983635299091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1525359566418484827489184602128384 rfl
  have hInt80 : (-1442609449785078135852983635299091 : Int) * 1099511627776 < ((-575922167748 : Int)+1) * 2754132334551493948363621007360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1228772768133009120874436405231615 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P02AtanValue.lo))) = N3.frac (-575922167748) 1099511627776 := root129_rdn_cert (-575922167748 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2754132334551493948363621007360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-575922167745 : Int)-1) * 2754132334551493948363621007360000 < (-1442609449779810006589903344763513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1809464278699286517318316208422911 rfl
  have hInt84 : (-1442609449779810006589903344763513 : Int) * 1099511627776 ≤ (-575922167745 : Int) * 2754132334551493948363621007360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 944668055852207431045304798937088 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P02AtanValue.hi))) = N3.frac (-575922167745) 1099511627776 := root129_rup_cert (-575922167745 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082P02.g.lo = N3.frac (-143980541937) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-575922167748 : Int) * 274877906944 = (-143980541937 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P02AtanValue.lo))) = q11EdgeS001G017082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082P02.g.hi = N3.frac (-575922167745) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-575922167745 : Int) * 1099511627776 = (-575922167745 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P02AtanValue.hi))) = q11EdgeS001G017082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082P02.l.lo = N3.frac (1416196345633) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1416196345633 : Int) * 2199023255552 = (1416196345633 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.lo) = q11EdgeS001G017082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082P02.l.hi = N3.frac (1416196345635) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1416196345635 : Int) * 2199023255552 = (1416196345635 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P02LogValue.hi) = q11EdgeS001G017082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082P02.a.lo = N3.frac (834419585249) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (834419585249 : Int) * 549755813888 = (834419585249 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G017082P02AtanValue.lo = q11EdgeS001G017082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082P02.a.hi = N3.frac (417209792625) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (417209792625 : Int) * 274877906944 = (417209792625 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G017082P02AtanValue.hi = q11EdgeS001G017082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082P02_exact : edge (q11EdgeS001G017082X - pinnedEdge 2) q11EdgeS001G017082Y = q11EdgeS001G017082P02 := by
  rw [q11EdgeS001G017082P02U_exact]
  exact q11EdgeS001G017082P02AtU_exact

end Li2Lean.P0.Q11Data
end
