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
def q11EdgeS001G017082P05U : Rat := ((955877135208564232957 : Rat) / 626217191564022402500)
def q11EdgeS001G017082P05LogArgument : Rat := ((917690519040087963562224765658941764963849 : Rat) / 392147971010331530427364025521872006250000)
def q11EdgeS001G017082P05AtanArgument : Rat := ((955877135208564232957 : Rat) / 63161866862500000000)
theorem q11EdgeS001G017082P05U_exact : q11EdgeS001G017082X - pinnedEdge 5 = q11EdgeS001G017082P05U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 32 - (28 : Int) * 1252434383128044805000) * (626217191564022402500 : Int) = (955877135208564232957 : Int) * 1252434383128044805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G017082X - pinnedEdge 5) = N3.frac (955877135208564232957) (626217191564022402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082P05U = N3.frac (955877135208564232957) (626217191564022402500) := rfl
  have hInt9 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (955877135208564232957 : Int) * 626217191564022402500 = (955877135208564232957 : Int) * 626217191564022402500 := rfl
  have hBridge12 : (q11EdgeS001G017082X - pinnedEdge 5) = q11EdgeS001G017082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082P05LogArgument_exact : q11EdgeS001G017082P05U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082P05LogArgument := by
  have hBridge1 : q11EdgeS001G017082P05U = N3.frac (955877135208564232957) (626217191564022402500) := rfl
  have hInt2 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (955877135208564232957 : Int) * (955877135208564232957 : Int) * (392147971010331530427364025521872006250000 : Int) = (913701097614531787968318515658941764963849 : Int) * 626217191564022402500 * 626217191564022402500 := rfl
  have hBridge6 : (q11EdgeS001G017082P05U * q11EdgeS001G017082P05U) = N3.frac (913701097614531787968318515658941764963849) (392147971010331530427364025521872006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05U ^ 2) = (q11EdgeS001G017082P05U * q11EdgeS001G017082P05U) := pow_two q11EdgeS001G017082P05U
  have hBridge8 : (q11EdgeS001G017082P05U ^ 2) = N3.frac (913701097614531787968318515658941764963849) (392147971010331530427364025521872006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((913701097614531787968318515658941764963849 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 392147971010331530427364025521872006250000) * (392147971010331530427364025521872006250000 : Int) = (917690519040087963562224765658941764963849 : Int) * 392147971010331530427364025521872006250000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082P05U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (917690519040087963562224765658941764963849) (392147971010331530427364025521872006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082P05LogArgument = N3.frac (917690519040087963562224765658941764963849) (392147971010331530427364025521872006250000) := rfl
  have hInt23 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (917690519040087963562224765658941764963849 : Int) * 392147971010331530427364025521872006250000 = (917690519040087963562224765658941764963849 : Int) * 392147971010331530427364025521872006250000 := rfl
  have hBridge26 : ((q11EdgeS001G017082P05U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082P05AtanArgument_exact : q11EdgeS001G017082P05U / q11EdgeS001G017082Y = q11EdgeS001G017082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G017082P05U = N3.frac (955877135208564232957) (626217191564022402500) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63161866862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (955877135208564232957 : Int) * 250486876625608961 * (63161866862500000000 : Int) = (955877135208564232957 : Int) * 626217191564022402500 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082P05U / q11EdgeS001G017082Y) = N3.frac (955877135208564232957) (63161866862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082P05AtanArgument = N3.frac (955877135208564232957) (63161866862500000000) := rfl
  have hInt10 : (63161866862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63161866862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (955877135208564232957 : Int) * 63161866862500000000 = (955877135208564232957 : Int) * 63161866862500000000 := rfl
  have hBridge13 : (q11EdgeS001G017082P05U / q11EdgeS001G017082Y) = q11EdgeS001G017082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082P05LogK : Int := 1
def q11EdgeS001G017082P05LogDown : Rat := ((80407418801 : Rat) / 68719476736)
def q11EdgeS001G017082P05LogUp : Rat := ((1286518700817 : Rat) / 1099511627776)
def q11EdgeS001G017082P05LogY : Rat := ((11687942065 : Rat) / 149126895537)
theorem q11EdgeS001G017082P05LogK_exact : logRed q11EdgeS001G017082P05LogArgument = q11EdgeS001G017082P05LogK := by
  have hBridge1 : q11EdgeS001G017082P05LogArgument = N3.frac (917690519040087963562224765658941764963849) (392147971010331530427364025521872006250000) := rfl
  have hInt2 : (392147971010331530427364025521872006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (110961630746382837518184765647866074088649 : Int) * 917690519040087963562224765658941764963849 + (-259668400810111235692016527957864921666737 : Int) * 392147971010331530427364025521872006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082P05LogArgument.num = (917690519040087963562224765658941764963849 : Int) ∧ q11EdgeS001G017082P05LogArgument.den = (392147971010331530427364025521872006250000 : Nat) := N3.canonical hInt2 (110961630746382837518184765647866074088649) (-259668400810111235692016527957864921666737) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 917690519040087963562224765658941764963849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (917690519040087963562224765658941764963849 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 917690519040087963562224765658941764963849 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 392147971010331530427364025521872006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (392147971010331530427364025521872006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 392147971010331530427364025521872006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (784295942020663060854728051043744012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (917690519040087963562224765658941764963849 : Int) * 1 * (784295942020663060854728051043744012500000 : Int) = (917690519040087963562224765658941764963849 : Int) * 392147971010331530427364025521872006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082P05LogArgument / pow2z (1 : Int)) = N3.frac (917690519040087963562224765658941764963849) (784295942020663060854728051043744012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (784295942020663060854728051043744012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784295942020663060854728051043744012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (917690519040087963562224765658941764963849 : Int) * 3 ≤ (4 : Int) * 784295942020663060854728051043744012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384112210962388352732237907198150755108453 rfl
  have hBridge42 : (q11EdgeS001G017082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (784295942020663060854728051043744012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784295942020663060854728051043744012499999 rfl
  have hInt45 : (2 : Int) * 784295942020663060854728051043744012500000 ≤ (917690519040087963562224765658941764963849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1184479673078937768977218194889337269891547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G017082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G017082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 917690519040087963562224765658941764963849 : Int) - (Nat.log2 392147971010331530427364025521872006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G017082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G017082P05LogDown_exact : rdn (q11EdgeS001G017082P05LogArgument / pow2z q11EdgeS001G017082P05LogK) = q11EdgeS001G017082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G017082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P05LogArgument = N3.frac (917690519040087963562224765658941764963849) (392147971010331530427364025521872006250000) := rfl
  have hInt10 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784295942020663060854728051043744012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (917690519040087963562224765658941764963849 : Int) * 1 * (784295942020663060854728051043744012500000 : Int) = (917690519040087963562224765658941764963849 : Int) * 392147971010331530427364025521872006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P05LogArgument / pow2z q11EdgeS001G017082P05LogK) = N3.frac (917690519040087963562224765658941764963849) (784295942020663060854728051043744012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784295942020663060854728051043744012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1286518700816 : Int) * 784295942020663060854728051043744012500000 ≤ (917690519040087963562224765658941764963849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 685134936820048813853925499013155584269824 rfl
  have hInt18 : (917690519040087963562224765658941764963849 : Int) * 1099511627776 < ((1286518700816 : Int)+1) * 784295942020663060854728051043744012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99161005200614247000802552030588428230175 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082P05LogArgument / pow2z q11EdgeS001G017082P05LogK)) = N3.frac (1286518700816) 1099511627776 := root129_rdn_cert (1286518700816 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P05LogDown = N3.frac (80407418801) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286518700816 : Int) * 68719476736 = (80407418801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082P05LogArgument / pow2z q11EdgeS001G017082P05LogK)) = q11EdgeS001G017082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P05LogUp_exact : rup (q11EdgeS001G017082P05LogArgument / pow2z q11EdgeS001G017082P05LogK) = q11EdgeS001G017082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G017082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P05LogArgument = N3.frac (917690519040087963562224765658941764963849) (392147971010331530427364025521872006250000) := rfl
  have hInt10 : (392147971010331530427364025521872006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784295942020663060854728051043744012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (917690519040087963562224765658941764963849 : Int) * 1 * (784295942020663060854728051043744012500000 : Int) = (917690519040087963562224765658941764963849 : Int) * 392147971010331530427364025521872006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P05LogArgument / pow2z q11EdgeS001G017082P05LogK) = N3.frac (917690519040087963562224765658941764963849) (784295942020663060854728051043744012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784295942020663060854728051043744012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1286518700817 : Int)-1) * 784295942020663060854728051043744012500000 < (917690519040087963562224765658941764963849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 685134936820048813853925499013155584269823 rfl
  have hInt18 : (917690519040087963562224765658941764963849 : Int) * 1099511627776 ≤ (1286518700817 : Int) * 784295942020663060854728051043744012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99161005200614247000802552030588428230176 rfl
  have hBridge19 : (rup (q11EdgeS001G017082P05LogArgument / pow2z q11EdgeS001G017082P05LogK)) = N3.frac (1286518700817) 1099511627776 := root129_rup_cert (1286518700817 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P05LogUp = N3.frac (1286518700817) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286518700817 : Int) * 1099511627776 = (1286518700817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082P05LogArgument / pow2z q11EdgeS001G017082P05LogK)) = q11EdgeS001G017082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P05LogY_exact : logCoordinate q11EdgeS001G017082P05LogDown = q11EdgeS001G017082P05LogY := by
  have hBridge1 : q11EdgeS001G017082P05LogDown = N3.frac (80407418801) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((80407418801 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (11687942065 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082P05LogDown - (1 : Rat)) = N3.frac (11687942065) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((80407418801 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (149126895537 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082P05LogDown + (1 : Rat)) = N3.frac (149126895537) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11687942065 : Int) * 68719476736 * (149126895537 : Int) = (11687942065 : Int) * 68719476736 * (149126895537 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082P05LogDown - (1 : Rat)) / (q11EdgeS001G017082P05LogDown + (1 : Rat))) = N3.frac (11687942065) (149126895537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082P05LogDown = ((q11EdgeS001G017082P05LogDown - (1 : Rat)) / (q11EdgeS001G017082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082P05LogDown = N3.frac (11687942065) (149126895537) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt23 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11687942065 : Int) * 149126895537 = (11687942065 : Int) * 149126895537 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082P05LogDown = q11EdgeS001G017082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082P05LogH0 : Rat := ((139901017515280736586467857853909293562355630540453780759187132378030677211381325924794039299989169129837823521716 : Rat) / 139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791)
def q11EdgeS001G017082P05LogH1 : Rat := ((2100394064494354192044568755206472842675753928802295193722760844494078275182001715133758533 : Rat) / 6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639)
def q11EdgeS001G017082P05LogH2 : Rat := ((283540972283630515726361610006817555538032704928202584875149255143456 : Rat) / 1411481975808443245866713384057324078172245073296444662209720446134155)
def q11EdgeS001G017082P05LogH3 : Rat := ((1822114686762076375297575255195631758308428157 : Rat) / 12693850477605028523410313713665746368151450799)
def q11EdgeS001G017082P05LogH4 : Rat := ((9105800466850725328892 : Rat) / 81542380232512138567353)
def q11EdgeS001G017082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P05LogP1 : Rat := ((136607989714796464225 : Rat) / 22238830972503310518369)
def q11EdgeS001G017082P05LogP2 : Rat := ((18661742853917936555109372318561704850625 : Rat) / 494565603023572539873129105727236871486420161)
def q11EdgeS001G017082P05LogP3 : Rat := ((2549343175848197892079780765391038063522423607839781781390625 : Rat) / 10998560850455401915844519875771356453290221350361906458777042437409)
def q11EdgeS001G017082P05LogP4 : Rat := ((348260646345757171503482146517675931194930802781336567241154912336715653562890625 : Rat) / 244595135694069943793746943977753575296965050771391803407867134905127802990517035027265921)
def q11EdgeS001G017082P05LogP5 : Rat := ((47575186794069564518079195554309027520490016044634912254617624695466510541821355124167367420400390625 : Rat) / 5439509879396932687311396955672988558092133223483239081990036400077869815165603189017321465705803352747318202849)
def q11EdgeS001G017082P05LogP6 : Rat := ((6499150628243775640165390963620421604872229221079791810413324734198218483653019842959942997077935017324361477558837890625 : Rat) / 120968340781170253865452452890366268440182253946374012461813224875598679369905102837616676814661522995842800081380550724178519682633281)
theorem q11EdgeS001G017082P05LogH6_exact : hsum (q11EdgeS001G017082P05LogY ^ 2) 6 0 = q11EdgeS001G017082P05LogH6 := by
  have hBridge1 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt2 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge6 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge8 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082P05LogH5_exact : hsum (q11EdgeS001G017082P05LogY ^ 2) 5 1 = q11EdgeS001G017082P05LogH5 := by
  have hBridge1 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt2 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge6 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge8 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (136607989714796464225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 22238830972503310518369 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH6)) = q11EdgeS001G017082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P05LogY ^ 2) 5 0 q11EdgeS001G017082P05LogH6 q11EdgeS001G017082P05LogH5 q11EdgeS001G017082P05LogH6_exact hBridge32
theorem q11EdgeS001G017082P05LogH4_exact : hsum (q11EdgeS001G017082P05LogY ^ 2) 4 2 = q11EdgeS001G017082P05LogH4 := by
  have hBridge1 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt2 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge6 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge8 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P05LogH4 = N3.frac (9105800466850725328892) (81542380232512138567353) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (244627140697536415702059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (136607989714796464225 : Int) * (1 : Int) * (244627140697536415702059 : Int) = (136607989714796464225 : Int) * 22238830972503310518369 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH5) = N3.frac (136607989714796464225) (244627140697536415702059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (244627140697536415702059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81542380232512138567353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 244627140697536415702059 + (136607989714796464225 : Int) * 9) * (81542380232512138567353 : Int) = (9105800466850725328892 : Int) * 9 * 244627140697536415702059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH5)) = N3.frac (9105800466850725328892) (81542380232512138567353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81542380232512138567353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81542380232512138567353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9105800466850725328892 : Int) * 81542380232512138567353 = (9105800466850725328892 : Int) * 81542380232512138567353 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH5)) = q11EdgeS001G017082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P05LogY ^ 2) 4 1 q11EdgeS001G017082P05LogH5 q11EdgeS001G017082P05LogH4 q11EdgeS001G017082P05LogH5_exact hBridge32
theorem q11EdgeS001G017082P05LogH3_exact : hsum (q11EdgeS001G017082P05LogY ^ 2) 3 3 = q11EdgeS001G017082P05LogH3 := by
  have hBridge1 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt2 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge6 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge8 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P05LogH3 = N3.frac (1822114686762076375297575255195631758308428157) (12693850477605028523410313713665746368151450799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P05LogH4 = N3.frac (9105800466850725328892) (81542380232512138567353) := rfl
  have hInt19 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81542380232512138567353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1813407211086432646201473387666535195450207257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (136607989714796464225 : Int) * (9105800466850725328892 : Int) * (1813407211086432646201473387666535195450207257 : Int) = (1243925096520532728014552504156651836888700 : Int) * 22238830972503310518369 * 81542380232512138567353 := rfl
  have hBridge23 : ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH4) = N3.frac (1243925096520532728014552504156651836888700) (1813407211086432646201473387666535195450207257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1813407211086432646201473387666535195450207257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12693850477605028523410313713665746368151450799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1813407211086432646201473387666535195450207257 + (1243925096520532728014552504156651836888700 : Int) * 7) * (12693850477605028523410313713665746368151450799 : Int) = (1822114686762076375297575255195631758308428157 : Int) * 7 * 1813407211086432646201473387666535195450207257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH4)) = N3.frac (1822114686762076375297575255195631758308428157) (12693850477605028523410313713665746368151450799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12693850477605028523410313713665746368151450799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12693850477605028523410313713665746368151450799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1822114686762076375297575255195631758308428157 : Int) * 12693850477605028523410313713665746368151450799 = (1822114686762076375297575255195631758308428157 : Int) * 12693850477605028523410313713665746368151450799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH4)) = q11EdgeS001G017082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P05LogY ^ 2) 3 2 q11EdgeS001G017082P05LogH4 q11EdgeS001G017082P05LogH3 q11EdgeS001G017082P05LogH4_exact hBridge32
theorem q11EdgeS001G017082P05LogH2_exact : hsum (q11EdgeS001G017082P05LogY ^ 2) 2 4 = q11EdgeS001G017082P05LogH2 := by
  have hBridge1 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt2 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge6 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge8 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P05LogH2 = N3.frac (283540972283630515726361610006817555538032704928202584875149255143456) (1411481975808443245866713384057324078172245073296444662209720446134155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P05LogH3 = N3.frac (1822114686762076375297575255195631758308428157) (12693850477605028523410313713665746368151450799) := rfl
  have hInt19 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12693850477605028523410313713665746368151450799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282296395161688649173342676811464815634449014659288932441944089226831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (136607989714796464225 : Int) * (1822114686762076375297575255195631758308428157 : Int) * (282296395161688649173342676811464815634449014659288932441944089226831 : Int) = (248915424388373310603786639070547980716738053782730486641033183325 : Int) * 22238830972503310518369 * 12693850477605028523410313713665746368151450799 := rfl
  have hBridge23 : ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH3) = N3.frac (248915424388373310603786639070547980716738053782730486641033183325) (282296395161688649173342676811464815634449014659288932441944089226831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282296395161688649173342676811464815634449014659288932441944089226831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1411481975808443245866713384057324078172245073296444662209720446134155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282296395161688649173342676811464815634449014659288932441944089226831 + (248915424388373310603786639070547980716738053782730486641033183325 : Int) * 5) * (1411481975808443245866713384057324078172245073296444662209720446134155 : Int) = (283540972283630515726361610006817555538032704928202584875149255143456 : Int) * 5 * 282296395161688649173342676811464815634449014659288932441944089226831 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH3)) = N3.frac (283540972283630515726361610006817555538032704928202584875149255143456) (1411481975808443245866713384057324078172245073296444662209720446134155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1411481975808443245866713384057324078172245073296444662209720446134155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1411481975808443245866713384057324078172245073296444662209720446134155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283540972283630515726361610006817555538032704928202584875149255143456 : Int) * 1411481975808443245866713384057324078172245073296444662209720446134155 = (283540972283630515726361610006817555538032704928202584875149255143456 : Int) * 1411481975808443245866713384057324078172245073296444662209720446134155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH3)) = q11EdgeS001G017082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P05LogY ^ 2) 2 3 q11EdgeS001G017082P05LogH3 q11EdgeS001G017082P05LogH2 q11EdgeS001G017082P05LogH3_exact hBridge32
theorem q11EdgeS001G017082P05LogH1_exact : hsum (q11EdgeS001G017082P05LogY ^ 2) 1 5 = q11EdgeS001G017082P05LogH1 := by
  have hBridge1 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt2 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge6 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge8 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P05LogH1 = N3.frac (2100394064494354192044568755206472842675753928802295193722760844494078275182001715133758533) (6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P05LogH2 = N3.frac (283540972283630515726361610006817555538032704928202584875149255143456) (1411481975808443245866713384057324078172245073296444662209720446134155) := rfl
  have hInt19 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1411481975808443245866713384057324078172245073296444662209720446134155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (136607989714796464225 : Int) * (283540972283630515726361610006817555538032704928202584875149255143456 : Int) * (6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639 : Int) = (7746792445089117364733790063470031801719605535943097899897579194651516263133748789372320 : Int) * 22238830972503310518369 * 1411481975808443245866713384057324078172245073296444662209720446134155 := rfl
  have hBridge23 : ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH2) = N3.frac (7746792445089117364733790063470031801719605535943097899897579194651516263133748789372320) (6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639 + (7746792445089117364733790063470031801719605535943097899897579194651516263133748789372320 : Int) * 3) * (6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639 : Int) = (2100394064494354192044568755206472842675753928802295193722760844494078275182001715133758533 : Int) * 3 * 6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH2)) = N3.frac (2100394064494354192044568755206472842675753928802295193722760844494078275182001715133758533) (6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2100394064494354192044568755206472842675753928802295193722760844494078275182001715133758533 : Int) * 6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639 = (2100394064494354192044568755206472842675753928802295193722760844494078275182001715133758533 : Int) * 6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH2)) = q11EdgeS001G017082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P05LogY ^ 2) 1 4 q11EdgeS001G017082P05LogH2 q11EdgeS001G017082P05LogH1 q11EdgeS001G017082P05LogH2_exact hBridge32
theorem q11EdgeS001G017082P05LogH0_exact : hsum (q11EdgeS001G017082P05LogY ^ 2) 0 6 = q11EdgeS001G017082P05LogH0 := by
  have hBridge1 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt2 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge6 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge8 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P05LogH0 = N3.frac (139901017515280736586467857853909293562355630540453780759187132378030677211381325924794039299989169129837823521716) (139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P05LogH1 = N3.frac (2100394064494354192044568755206472842675753928802295193722760844494078275182001715133758533) (6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639) := rfl
  have hInt19 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (136607989714796464225 : Int) * (2100394064494354192044568755206472842675753928802295193722760844494078275182001715133758533 : Int) * (139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791 : Int) = (286930610759464278808669324969253904657544471050644321442864776032018622130844073349455013540216409323322981925 : Int) * 22238830972503310518369 * 6277941816147795224039504895429008432622102969799056287468589795898280276756603899033158639 := rfl
  have hBridge23 : ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH1) = N3.frac (286930610759464278808669324969253904657544471050644321442864776032018622130844073349455013540216409323322981925) (139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791 + (286930610759464278808669324969253904657544471050644321442864776032018622130844073349455013540216409323322981925 : Int) * 1) * (139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791 : Int) = (139901017515280736586467857853909293562355630540453780759187132378030677211381325924794039299989169129837823521716 : Int) * 1 * 139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH1)) = N3.frac (139901017515280736586467857853909293562355630540453780759187132378030677211381325924794039299989169129837823521716) (139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139901017515280736586467857853909293562355630540453780759187132378030677211381325924794039299989169129837823521716 : Int) * 139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791 = (139901017515280736586467857853909293562355630540453780759187132378030677211381325924794039299989169129837823521716 : Int) * 139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P05LogY ^ 2) * q11EdgeS001G017082P05LogH1)) = q11EdgeS001G017082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P05LogY ^ 2) 0 5 q11EdgeS001G017082P05LogH1 q11EdgeS001G017082P05LogH0 q11EdgeS001G017082P05LogH1_exact hBridge32
theorem q11EdgeS001G017082P05LogP0_exact : (q11EdgeS001G017082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P05LogP0 := by
  have hBridge1 : q11EdgeS001G017082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082P05LogP1_exact : (q11EdgeS001G017082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P05LogP1 := by
  have hBridge1 : q11EdgeS001G017082P05LogP1 = N3.frac (136607989714796464225) (22238830972503310518369) := rfl
  have hBridge2 : q11EdgeS001G017082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt4 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge8 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge10 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (136607989714796464225 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 1 * 22238830972503310518369 := rfl
  have hBridge15 : (q11EdgeS001G017082P05LogP0 * (q11EdgeS001G017082P05LogY ^ 2)) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136607989714796464225 : Int) * 22238830972503310518369 = (136607989714796464225 : Int) * 22238830972503310518369 := rfl
  have hBridge19 : (q11EdgeS001G017082P05LogP0 * (q11EdgeS001G017082P05LogY ^ 2)) = q11EdgeS001G017082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P05LogY ^ 2) 0 q11EdgeS001G017082P05LogP0 q11EdgeS001G017082P05LogP1 q11EdgeS001G017082P05LogP0_exact hBridge19
theorem q11EdgeS001G017082P05LogP2_exact : (q11EdgeS001G017082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P05LogP2 := by
  have hBridge1 : q11EdgeS001G017082P05LogP2 = N3.frac (18661742853917936555109372318561704850625) (494565603023572539873129105727236871486420161) := rfl
  have hBridge2 : q11EdgeS001G017082P05LogP1 = N3.frac (136607989714796464225) (22238830972503310518369) := rfl
  have hBridge3 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt4 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge8 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge10 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge9.trans hBridge8
  have hInt11 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (494565603023572539873129105727236871486420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136607989714796464225 : Int) * (136607989714796464225 : Int) * (494565603023572539873129105727236871486420161 : Int) = (18661742853917936555109372318561704850625 : Int) * 22238830972503310518369 * 22238830972503310518369 := rfl
  have hBridge15 : (q11EdgeS001G017082P05LogP1 * (q11EdgeS001G017082P05LogY ^ 2)) = N3.frac (18661742853917936555109372318561704850625) (494565603023572539873129105727236871486420161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (494565603023572539873129105727236871486420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (494565603023572539873129105727236871486420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18661742853917936555109372318561704850625 : Int) * 494565603023572539873129105727236871486420161 = (18661742853917936555109372318561704850625 : Int) * 494565603023572539873129105727236871486420161 := rfl
  have hBridge19 : (q11EdgeS001G017082P05LogP1 * (q11EdgeS001G017082P05LogY ^ 2)) = q11EdgeS001G017082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P05LogY ^ 2) 1 q11EdgeS001G017082P05LogP1 q11EdgeS001G017082P05LogP2 q11EdgeS001G017082P05LogP1_exact hBridge19
theorem q11EdgeS001G017082P05LogP3_exact : (q11EdgeS001G017082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P05LogP3 := by
  have hBridge1 : q11EdgeS001G017082P05LogP3 = N3.frac (2549343175848197892079780765391038063522423607839781781390625) (10998560850455401915844519875771356453290221350361906458777042437409) := rfl
  have hBridge2 : q11EdgeS001G017082P05LogP2 = N3.frac (18661742853917936555109372318561704850625) (494565603023572539873129105727236871486420161) := rfl
  have hBridge3 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt4 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge8 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge10 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge9.trans hBridge8
  have hInt11 : (494565603023572539873129105727236871486420161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10998560850455401915844519875771356453290221350361906458777042437409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18661742853917936555109372318561704850625 : Int) * (136607989714796464225 : Int) * (10998560850455401915844519875771356453290221350361906458777042437409 : Int) = (2549343175848197892079780765391038063522423607839781781390625 : Int) * 494565603023572539873129105727236871486420161 * 22238830972503310518369 := rfl
  have hBridge15 : (q11EdgeS001G017082P05LogP2 * (q11EdgeS001G017082P05LogY ^ 2)) = N3.frac (2549343175848197892079780765391038063522423607839781781390625) (10998560850455401915844519875771356453290221350361906458777042437409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10998560850455401915844519875771356453290221350361906458777042437409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10998560850455401915844519875771356453290221350361906458777042437409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2549343175848197892079780765391038063522423607839781781390625 : Int) * 10998560850455401915844519875771356453290221350361906458777042437409 = (2549343175848197892079780765391038063522423607839781781390625 : Int) * 10998560850455401915844519875771356453290221350361906458777042437409 := rfl
  have hBridge19 : (q11EdgeS001G017082P05LogP2 * (q11EdgeS001G017082P05LogY ^ 2)) = q11EdgeS001G017082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P05LogY ^ 2) 2 q11EdgeS001G017082P05LogP2 q11EdgeS001G017082P05LogP3 q11EdgeS001G017082P05LogP2_exact hBridge19
theorem q11EdgeS001G017082P05LogP4_exact : (q11EdgeS001G017082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P05LogP4 := by
  have hBridge1 : q11EdgeS001G017082P05LogP4 = N3.frac (348260646345757171503482146517675931194930802781336567241154912336715653562890625) (244595135694069943793746943977753575296965050771391803407867134905127802990517035027265921) := rfl
  have hBridge2 : q11EdgeS001G017082P05LogP3 = N3.frac (2549343175848197892079780765391038063522423607839781781390625) (10998560850455401915844519875771356453290221350361906458777042437409) := rfl
  have hBridge3 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt4 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge8 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge10 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge9.trans hBridge8
  have hInt11 : (10998560850455401915844519875771356453290221350361906458777042437409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (244595135694069943793746943977753575296965050771391803407867134905127802990517035027265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2549343175848197892079780765391038063522423607839781781390625 : Int) * (136607989714796464225 : Int) * (244595135694069943793746943977753575296965050771391803407867134905127802990517035027265921 : Int) = (348260646345757171503482146517675931194930802781336567241154912336715653562890625 : Int) * 10998560850455401915844519875771356453290221350361906458777042437409 * 22238830972503310518369 := rfl
  have hBridge15 : (q11EdgeS001G017082P05LogP3 * (q11EdgeS001G017082P05LogY ^ 2)) = N3.frac (348260646345757171503482146517675931194930802781336567241154912336715653562890625) (244595135694069943793746943977753575296965050771391803407867134905127802990517035027265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (244595135694069943793746943977753575296965050771391803407867134905127802990517035027265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (244595135694069943793746943977753575296965050771391803407867134905127802990517035027265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (348260646345757171503482146517675931194930802781336567241154912336715653562890625 : Int) * 244595135694069943793746943977753575296965050771391803407867134905127802990517035027265921 = (348260646345757171503482146517675931194930802781336567241154912336715653562890625 : Int) * 244595135694069943793746943977753575296965050771391803407867134905127802990517035027265921 := rfl
  have hBridge19 : (q11EdgeS001G017082P05LogP3 * (q11EdgeS001G017082P05LogY ^ 2)) = q11EdgeS001G017082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P05LogY ^ 2) 3 q11EdgeS001G017082P05LogP3 q11EdgeS001G017082P05LogP4 q11EdgeS001G017082P05LogP3_exact hBridge19
theorem q11EdgeS001G017082P05LogP5_exact : (q11EdgeS001G017082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P05LogP5 := by
  have hBridge1 : q11EdgeS001G017082P05LogP5 = N3.frac (47575186794069564518079195554309027520490016044634912254617624695466510541821355124167367420400390625) (5439509879396932687311396955672988558092133223483239081990036400077869815165603189017321465705803352747318202849) := rfl
  have hBridge2 : q11EdgeS001G017082P05LogP4 = N3.frac (348260646345757171503482146517675931194930802781336567241154912336715653562890625) (244595135694069943793746943977753575296965050771391803407867134905127802990517035027265921) := rfl
  have hBridge3 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt4 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge8 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge10 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge9.trans hBridge8
  have hInt11 : (244595135694069943793746943977753575296965050771391803407867134905127802990517035027265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5439509879396932687311396955672988558092133223483239081990036400077869815165603189017321465705803352747318202849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (348260646345757171503482146517675931194930802781336567241154912336715653562890625 : Int) * (136607989714796464225 : Int) * (5439509879396932687311396955672988558092133223483239081990036400077869815165603189017321465705803352747318202849 : Int) = (47575186794069564518079195554309027520490016044634912254617624695466510541821355124167367420400390625 : Int) * 244595135694069943793746943977753575296965050771391803407867134905127802990517035027265921 * 22238830972503310518369 := rfl
  have hBridge15 : (q11EdgeS001G017082P05LogP4 * (q11EdgeS001G017082P05LogY ^ 2)) = N3.frac (47575186794069564518079195554309027520490016044634912254617624695466510541821355124167367420400390625) (5439509879396932687311396955672988558092133223483239081990036400077869815165603189017321465705803352747318202849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5439509879396932687311396955672988558092133223483239081990036400077869815165603189017321465705803352747318202849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5439509879396932687311396955672988558092133223483239081990036400077869815165603189017321465705803352747318202849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47575186794069564518079195554309027520490016044634912254617624695466510541821355124167367420400390625 : Int) * 5439509879396932687311396955672988558092133223483239081990036400077869815165603189017321465705803352747318202849 = (47575186794069564518079195554309027520490016044634912254617624695466510541821355124167367420400390625 : Int) * 5439509879396932687311396955672988558092133223483239081990036400077869815165603189017321465705803352747318202849 := rfl
  have hBridge19 : (q11EdgeS001G017082P05LogP4 * (q11EdgeS001G017082P05LogY ^ 2)) = q11EdgeS001G017082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P05LogY ^ 2) 4 q11EdgeS001G017082P05LogP4 q11EdgeS001G017082P05LogP5 q11EdgeS001G017082P05LogP4_exact hBridge19
theorem q11EdgeS001G017082P05LogP6_exact : (q11EdgeS001G017082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P05LogP6 := by
  have hBridge1 : q11EdgeS001G017082P05LogP6 = N3.frac (6499150628243775640165390963620421604872229221079791810413324734198218483653019842959942997077935017324361477558837890625) (120968340781170253865452452890366268440182253946374012461813224875598679369905102837616676814661522995842800081380550724178519682633281) := rfl
  have hBridge2 : q11EdgeS001G017082P05LogP5 = N3.frac (47575186794069564518079195554309027520490016044634912254617624695466510541821355124167367420400390625) (5439509879396932687311396955672988558092133223483239081990036400077869815165603189017321465705803352747318202849) := rfl
  have hBridge3 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hInt4 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge8 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge10 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge9.trans hBridge8
  have hInt11 : (5439509879396932687311396955672988558092133223483239081990036400077869815165603189017321465705803352747318202849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120968340781170253865452452890366268440182253946374012461813224875598679369905102837616676814661522995842800081380550724178519682633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47575186794069564518079195554309027520490016044634912254617624695466510541821355124167367420400390625 : Int) * (136607989714796464225 : Int) * (120968340781170253865452452890366268440182253946374012461813224875598679369905102837616676814661522995842800081380550724178519682633281 : Int) = (6499150628243775640165390963620421604872229221079791810413324734198218483653019842959942997077935017324361477558837890625 : Int) * 5439509879396932687311396955672988558092133223483239081990036400077869815165603189017321465705803352747318202849 * 22238830972503310518369 := rfl
  have hBridge15 : (q11EdgeS001G017082P05LogP5 * (q11EdgeS001G017082P05LogY ^ 2)) = N3.frac (6499150628243775640165390963620421604872229221079791810413324734198218483653019842959942997077935017324361477558837890625) (120968340781170253865452452890366268440182253946374012461813224875598679369905102837616676814661522995842800081380550724178519682633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120968340781170253865452452890366268440182253946374012461813224875598679369905102837616676814661522995842800081380550724178519682633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120968340781170253865452452890366268440182253946374012461813224875598679369905102837616676814661522995842800081380550724178519682633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6499150628243775640165390963620421604872229221079791810413324734198218483653019842959942997077935017324361477558837890625 : Int) * 120968340781170253865452452890366268440182253946374012461813224875598679369905102837616676814661522995842800081380550724178519682633281 = (6499150628243775640165390963620421604872229221079791810413324734198218483653019842959942997077935017324361477558837890625 : Int) * 120968340781170253865452452890366268440182253946374012461813224875598679369905102837616676814661522995842800081380550724178519682633281 := rfl
  have hBridge19 : (q11EdgeS001G017082P05LogP5 * (q11EdgeS001G017082P05LogY ^ 2)) = q11EdgeS001G017082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P05LogY ^ 2) 5 q11EdgeS001G017082P05LogP5 q11EdgeS001G017082P05LogP6 q11EdgeS001G017082P05LogP5_exact hBridge19
def q11EdgeS001G017082P05LogPositive : QI := ⟨((467413917455 : Rat) / 549755813888), ((934827834911 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082P05LogPositive_exact : logPos q11EdgeS001G017082P05LogArgument q11EdgeS001G017082P05LogK = q11EdgeS001G017082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082P05LogArgument q11EdgeS001G017082P05LogK q11EdgeS001G017082P05LogDown q11EdgeS001G017082P05LogUp q11EdgeS001G017082P05LogY q11EdgeS001G017082P05LogH0 q11EdgeS001G017082P05LogP6 q11EdgeS001G017082P05LogPositive
    q11EdgeS001G017082P05LogDown_exact q11EdgeS001G017082P05LogUp_exact q11EdgeS001G017082P05LogY_exact q11EdgeS001G017082P05LogH0_exact q11EdgeS001G017082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P05LogDown = N3.frac (80407418801) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G017082P05LogUp = N3.frac (1286518700817) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082P05LogY = N3.frac (11687942065) (149126895537) := rfl
  have hBridge7 : q11EdgeS001G017082P05LogH0 = N3.frac (139901017515280736586467857853909293562355630540453780759187132378030677211381325924794039299989169129837823521716) (139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791) := rfl
  have hBridge8 : q11EdgeS001G017082P05LogP6 = N3.frac (6499150628243775640165390963620421604872229221079791810413324734198218483653019842959942997077935017324361477558837890625) (120968340781170253865452452890366268440182253946374012461813224875598679369905102837616676814661522995842800081380550724178519682633281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (80407418801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80407418800 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (149126895537 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149126895536 rfl
  have hInt15 : (0 : Int) * 149126895537 ≤ (11687942065 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11687942065 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G017082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11687942065 : Int) * (139901017515280736586467857853909293562355630540453780759187132378030677211381325924794039299989169129837823521716 : Int) * (20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767 : Int) = (1635154987553151501433162185581147056921890074683368428323590919727908234039340696031875278395606563917030944167510877383540 : Int) * 149126895537 * 139614086904521272307659188528940039657698086069403136437744267601998658589250481851444584286448952720514500539791 := rfl
  have hBridge21 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogH0) = N3.frac (1635154987553151501433162185581147056921890074683368428323590919727908234039340696031875278395606563917030944167510877383540) (20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1635154987553151501433162185581147056921890074683368428323590919727908234039340696031875278395606563917030944167510877383540 : Int) * (20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767 : Int) = (3270309975106303002866324371162294113843780149366736856647181839455816468078681392063750556791213127834061888335021754767080 : Int) * 1 * 20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogH0)) = N3.frac (3270309975106303002866324371162294113843780149366736856647181839455816468078681392063750556791213127834061888335021754767080) (20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (120968340781170253865452452890366268440182253946374012461813224875598679369905102837616676814661522995842800081380550724178519682633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18039633118957793424805098395422064227347558917502123356324356987628494078730995252468504437389118849814372533009612486588099804851351688766566897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11687942065 : Int) * (6499150628243775640165390963620421604872229221079791810413324734198218483653019842959942997077935017324361477558837890625 : Int) * (18039633118957793424805098395422064227347558917502123356324356987628494078730995252468504437389118849814372533009612486588099804851351688766566897 : Int) = (75961696014621602379111376600870010368620936863380683422372403197340301863148645486811211865549368772321908262825494894351806640625 : Int) * 149126895537 * 120968340781170253865452452890366268440182253946374012461813224875598679369905102837616676814661522995842800081380550724178519682633281 := rfl
  have hBridge31 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogP6) = N3.frac (75961696014621602379111376600870010368620936863380683422372403197340301863148645486811211865549368772321908262825494894351806640625) (18039633118957793424805098395422064227347558917502123356324356987628494078730995252468504437389118849814372533009612486588099804851351688766566897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (149126895537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (11687942065 : Int) * (11687942065 : Int) * (22238830972503310518369 : Int) = (136607989714796464225 : Int) * 149126895537 * 149126895537 := rfl
  have hBridge36 : (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) = N3.frac (136607989714796464225) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G017082P05LogY ^ 2) = (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogY) := pow_two q11EdgeS001G017082P05LogY
  have hBridge38 : (q11EdgeS001G017082P05LogY ^ 2) = N3.frac (136607989714796464225) (22238830972503310518369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 22238830972503310518369 - (136607989714796464225 : Int) * 1) * (22238830972503310518369 : Int) = (22102222982788514054144 : Int) * 1 * 22238830972503310518369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G017082P05LogY ^ 2)) = N3.frac (22102222982788514054144) (22238830972503310518369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (18039633118957793424805098395422064227347558917502123356324356987628494078730995252468504437389118849814372533009612486588099804851351688766566897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22238830972503310518369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17928819829418415814629022970390994396722773524459230639650446141720380941388837622482082612862304075629914398749026036690501135140183665092329472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (22102222982788514054144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (75961696014621602379111376600870010368620936863380683422372403197340301863148645486811211865549368772321908262825494894351806640625 : Int) * 22238830972503310518369 * (17928819829418415814629022970390994396722773524459230639650446141720380941388837622482082612862304075629914398749026036690501135140183665092329472 : Int) = (75961696014621602379111376600870010368620936863380683422372403197340301863148645486811211865549368772321908262825494894351806640625 : Int) * 18039633118957793424805098395422064227347558917502123356324356987628494078730995252468504437389118849814372533009612486588099804851351688766566897 * (22102222982788514054144 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogP6) / ((1 : Rat) - (q11EdgeS001G017082P05LogY ^ 2))) = N3.frac (75961696014621602379111376600870010368620936863380683422372403197340301863148645486811211865549368772321908262825494894351806640625) (17928819829418415814629022970390994396722773524459230639650446141720380941388837622482082612862304075629914398749026036690501135140183665092329472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17928819829418415814629022970390994396722773524459230639650446141720380941388837622482082612862304075629914398749026036690501135140183665092329472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8964409914709207907314511485195497198361386762229615319825223070860190470694418811241041306431152037814957199374513018345250567570091832546164736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (75961696014621602379111376600870010368620936863380683422372403197340301863148645486811211865549368772321908262825494894351806640625 : Int) * (8964409914709207907314511485195497198361386762229615319825223070860190470694418811241041306431152037814957199374513018345250567570091832546164736 : Int) = (75961696014621602379111376600870010368620936863380683422372403197340301863148645486811211865549368772321908262825494894351806640625 : Int) * 1 * 17928819829418415814629022970390994396722773524459230639650446141720380941388837622482082612862304075629914398749026036690501135140183665092329472 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogP6) / ((1 : Rat) - (q11EdgeS001G017082P05LogY ^ 2)))) = N3.frac (75961696014621602379111376600870010368620936863380683422372403197340301863148645486811211865549368772321908262825494894351806640625) (8964409914709207907314511485195497198361386762229615319825223070860190470694418811241041306431152037814957199374513018345250567570091832546164736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G017082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G017082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G017082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G017082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1286518700817 : Int) * 68719476736 - (80407418801 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS001G017082P05LogUp - q11EdgeS001G017082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1286518700816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (80407418801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1286518700816 : Int) = (1 : Int) * 1099511627776 * (80407418801 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G017082P05LogUp - q11EdgeS001G017082P05LogDown) / q11EdgeS001G017082P05LogDown) = N3.frac (1) (1286518700816) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8964409914709207907314511485195497198361386762229615319825223070860190470694418811241041306431152037814957199374513018345250567570091832546164736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3270309975106303002866324371162294113843780149366736856647181839455816468078681392063750556791213127834061888335021754767080 : Int) * 8964409914709207907314511485195497198361386762229615319825223070860190470694418811241041306431152037814957199374513018345250567570091832546164736 - (75961696014621602379111376600870010368620936863380683422372403197340301863148645486811211865549368772321908262825494894351806640625 : Int) * 20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767) * (690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672 : Int) = (108421680438949746199086355769108450969859113871476942777845285893348893457360372441656787842687408238853577687534071132487220225366715724731841155 : Int) * 20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767 * 8964409914709207907314511485195497198361386762229615319825223070860190470694418811241041306431152037814957199374513018345250567570091832546164736 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogP6) / ((1 : Rat) - (q11EdgeS001G017082P05LogY ^ 2))))) = N3.frac (108421680438949746199086355769108450969859113871476942777845285893348893457360372441656787842687408238853577687534071132487220225366715724731841155) (690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G017082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (329141408649734978133782093219782487999833479257431211293479049900166829225287555916576471612548211532474376846235991674701830722282920411136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((108421680438949746199086355769108450969859113871476942777845285893348893457360372441656787842687408238853577687534071132487220225366715724731841155 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672) * (329141408649734978133782093219782487999833479257431211293479049900166829225287555916576471612548211532474376846235991674701830722282920411136000000000000000000000 : Int) = (279842925399208739070671120434165689148723577267507860301197252322531951753544760383568204629622496731755122940780195405378330058450972902401081042751725097077087 : Int) * 690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogP6) / ((1 : Rat) - (q11EdgeS001G017082P05LogY ^ 2))))) + ((q11EdgeS001G017082P05LogK : Rat) * L2.lo)) = N3.frac (279842925399208739070671120434165689148723577267507860301197252322531951753544760383568204629622496731755122940780195405378330058450972902401081042751725097077087) (329141408649734978133782093219782487999833479257431211293479049900166829225287555916576471612548211532474376846235991674701830722282920411136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8964409914709207907314511485195497198361386762229615319825223070860190470694418811241041306431152037814957199374513018345250567570091832546164736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3270309975106303002866324371162294113843780149366736856647181839455816468078681392063750556791213127834061888335021754767080 : Int) * 8964409914709207907314511485195497198361386762229615319825223070860190470694418811241041306431152037814957199374513018345250567570091832546164736 + (75961696014621602379111376600870010368620936863380683422372403197340301863148645486811211865549368772321908262825494894351806640625 : Int) * 20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767) * (690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672 : Int) = (108421680438961444300272607495874834121855647853073710402122246518595938807452762848143712734092377165480872290325008706359695351580445902954497405 : Int) * 20820215353304183468418622732753429995370179719156716459491647698603827451853284398187290873429664657035217878891142568812767 * 8964409914709207907314511485195497198361386762229615319825223070860190470694418811241041306431152037814957199374513018345250567570091832546164736 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogP6) / ((1 : Rat) - (q11EdgeS001G017082P05LogY ^ 2))))) = N3.frac (108421680438961444300272607495874834121855647853073710402122246518595938807452762848143712734092377165480872290325008706359695351580445902954497405) (690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1286518700816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((108421680438961444300272607495874834121855647853073710402122246518595938807452762848143712734092377165480872290325008706359695351580445902954497405 : Int) * 1286518700816 + (1 : Int) * 690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672) * (690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672 : Int) = (108421680439497977164501318817095885122702876632245352521966769889949508021356705470740533960574785901386190400674288609020127028043191485828105597 : Int) * 690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672 * 1286518700816 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogP6) / ((1 : Rat) - (q11EdgeS001G017082P05LogY ^ 2))))) + ((q11EdgeS001G017082P05LogUp - q11EdgeS001G017082P05LogDown) / q11EdgeS001G017082P05LogDown)) = N3.frac (108421680439497977164501318817095885122702876632245352521966769889949508021356705470740533960574785901386190400674288609020127028043191485828105597) (690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G017082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (329141408649734978133782093219782487999833479257431211293479049900166829225287555916576471612548211532474376846235991674701830722282920411136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((108421680439497977164501318817095885122702876632245352521966769889949508021356705470740533960574785901386190400674288609020127028043191485828105597 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672) * (329141408649734978133782093219782487999833479257431211293479049900166829225287555916576471612548211532474376846235991674701830722282920411136000000000000000000000 : Int) = (279842925399470155966587688528142684217133964375895074498544564666745578111397159830789951448227370346542307128543131131279294083485073083746471713386422568269473 : Int) * 690259563432609008863217384360053284273826780691680379626542176456234666243470248465560180595198706911751704351837502412584293702897071106054684672 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogP6) / ((1 : Rat) - (q11EdgeS001G017082P05LogY ^ 2))))) + ((q11EdgeS001G017082P05LogUp - q11EdgeS001G017082P05LogDown) / q11EdgeS001G017082P05LogDown)) + ((q11EdgeS001G017082P05LogK : Rat) * L2.hi)) = N3.frac (279842925399470155966587688528142684217133964375895074498544564666745578111397159830789951448227370346542307128543131131279294083485073083746471713386422568269473) (329141408649734978133782093219782487999833479257431211293479049900166829225287555916576471612548211532474376846235991674701830722282920411136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (329141408649734978133782093219782487999833479257431211293479049900166829225287555916576471612548211532474376846235991674701830722282920411136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (934827834910 : Int) * 329141408649734978133782093219782487999833479257431211293479049900166829225287555916576471612548211532474376846235991674701830722282920411136000000000000000000000 ≤ (279842925399208739070671120434165689148723577267507860301197252322531951753544760383568204629622496731755122940780195405378330058450972902401081042751725097077087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22439163898346594946198682384492339310463892902439723188894221835018547754211258428569595025600391826006621412586433758954460595765862580284707719299547122368512 rfl
  have hInt114 : (279842925399208739070671120434165689148723577267507860301197252322531951753544760383568204629622496731755122940780195405378330058450972902401081042751725097077087 : Int) * 1099511627776 < ((934827834910 : Int)+1) * 329141408649734978133782093219782487999833479257431211293479049900166829225287555916576471612548211532474376846235991674701830722282920411136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306702244751388383187583410835290148689369586354991488104584828065148281471076297488006876586947819706467755433649557915747370126517057830851292280700452877631487 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogP6) / ((1 : Rat) - (q11EdgeS001G017082P05LogY ^ 2))))) + ((q11EdgeS001G017082P05LogK : Rat) * L2.lo))) = N3.frac (934827834910) 1099511627776 := root129_rdn_cert (934827834910 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (329141408649734978133782093219782487999833479257431211293479049900166829225287555916576471612548211532474376846235991674701830722282920411136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((934827834911 : Int)-1) * 329141408649734978133782093219782487999833479257431211293479049900166829225287555916576471612548211532474376846235991674701830722282920411136000000000000000000000 < (279842925399470155966587688528142684217133964375895074498544564666745578111397159830789951448227370346542307128543131131279294083485073083746471713386422568269473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309870080655721547442390271549521545639575517133760419993916953237168543516356703778963584587010461936760501398419553091814764894293148524485207335350745639682047 rfl
  have hInt118 : (279842925399470155966587688528142684217133964375895074498544564666745578111397159830789951448227370346542307128543131131279294083485073083746471713386422568269473 : Int) * 1099511627776 ≤ (934827834911 : Int) * 329141408649734978133782093219782487999833479257431211293479049900166829225287555916576471612548211532474376846235991674701830722282920411136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19271327994013430691391821670260942360257962123670791299562096662998285708930852137612887025537749595713875447816438582887065827989771886650792664649254360317952 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogP6) / ((1 : Rat) - (q11EdgeS001G017082P05LogY ^ 2))))) + ((q11EdgeS001G017082P05LogUp - q11EdgeS001G017082P05LogDown) / q11EdgeS001G017082P05LogDown)) + ((q11EdgeS001G017082P05LogK : Rat) * L2.hi))) = N3.frac (934827834911) 1099511627776 := root129_rup_cert (934827834911 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G017082P05LogPositive.lo = N3.frac (467413917455) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G017082P05LogPositive.hi = N3.frac (934827834911) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (934827834910 : Int) * 549755813888 = (467413917455 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogP6) / ((1 : Rat) - (q11EdgeS001G017082P05LogY ^ 2))))) + ((q11EdgeS001G017082P05LogK : Rat) * L2.lo))) = q11EdgeS001G017082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (934827834911 : Int) * 1099511627776 = (934827834911 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082P05LogY * q11EdgeS001G017082P05LogP6) / ((1 : Rat) - (q11EdgeS001G017082P05LogY ^ 2))))) + ((q11EdgeS001G017082P05LogUp - q11EdgeS001G017082P05LogDown) / q11EdgeS001G017082P05LogDown)) + ((q11EdgeS001G017082P05LogK : Rat) * L2.hi))) = q11EdgeS001G017082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G017082P05LogValue : QI := ⟨((467413917455 : Rat) / 549755813888), ((934827834911 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082P05LogValue_exact : logI q11EdgeS001G017082P05LogArgument = q11EdgeS001G017082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082P05LogArgument q11EdgeS001G017082P05LogK q11EdgeS001G017082P05LogPositive q11EdgeS001G017082P05LogValue q11EdgeS001G017082P05LogK_exact q11EdgeS001G017082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P05LogArgument = N3.frac (917690519040087963562224765658941764963849) (392147971010331530427364025521872006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (392147971010331530427364025521872006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392147971010331530427364025521872006249999 rfl
  have hInt7 : (0 : Int) * 392147971010331530427364025521872006250000 < (917690519040087963562224765658941764963849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917690519040087963562224765658941764963848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P05LogPositive.lo = N3.frac (467413917455) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G017082P05LogPositive.hi = N3.frac (934827834911) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G017082P05LogValue.lo = N3.frac (467413917455) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G017082P05LogValue.hi = N3.frac (934827834911) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (467413917455 : Int) * 549755813888 = (467413917455 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G017082P05LogPositive.lo = q11EdgeS001G017082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (934827834911 : Int) * 1099511627776 = (934827834911 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G017082P05LogPositive.hi = q11EdgeS001G017082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082P05AtanMagnitude : Rat := ((955877135208564232957 : Rat) / 63161866862500000000)
def q11EdgeS001G017082P05AtanReduced : Rat := ((63161866862500000000 : Rat) / 955877135208564232957)
def q11EdgeS001G017082P05AtanRatio : Rat := ((63161866862500000000 : Rat) / 955877135208564232957)
def q11EdgeS001G017082P05AtanDown : Rat := ((9081607417 : Rat) / 137438953472)
def q11EdgeS001G017082P05AtanUp : Rat := ((72652859337 : Rat) / 1099511627776)
def q11EdgeS001G017082P05AtanIndex : Nat := 0
theorem q11EdgeS001G017082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082P05AtanArgument = q11EdgeS001G017082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082P05AtanArgument = N3.frac (955877135208564232957) (63161866862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63161866862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63161866862499999999 rfl
  have hInt5 : (0 : Int) * 63161866862500000000 ≤ (955877135208564232957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 955877135208564232957 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082P05AtanMagnitude = N3.frac (955877135208564232957) (63161866862500000000) := rfl
  have hInt8 : (63161866862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63161866862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (955877135208564232957 : Int) * 63161866862500000000 = (955877135208564232957 : Int) * 63161866862500000000 := rfl
  have hBridge11 : q11EdgeS001G017082P05AtanArgument = q11EdgeS001G017082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082P05AtanMagnitude = q11EdgeS001G017082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G017082P05AtanMagnitude = N3.frac (955877135208564232957) (63161866862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63161866862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63161866862499999999 rfl
  have hInt5 : (1 : Int) * 63161866862500000000 < (955877135208564232957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892715268346064232956 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (63161866862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (955877135208564232957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (955877135208564232957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 63161866862500000000 * (955877135208564232957 : Int) = (63161866862500000000 : Int) * 1 * (955877135208564232957 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082P05AtanMagnitude) = N3.frac (63161866862500000000) (955877135208564232957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082P05AtanReduced = N3.frac (63161866862500000000) (955877135208564232957) := rfl
  have hInt14 : (955877135208564232957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (955877135208564232957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (63161866862500000000 : Int) * 955877135208564232957 = (63161866862500000000 : Int) * 955877135208564232957 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082P05AtanMagnitude) = q11EdgeS001G017082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082P05AtanIndex_exact : atIdx q11EdgeS001G017082P05AtanReduced = q11EdgeS001G017082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G017082P05AtanReduced = N3.frac (63161866862500000000) (955877135208564232957) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (955877135208564232957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 955877135208564232956 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (63161866862500000000 : Int) * 8 < (1 : Int) * 955877135208564232957 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450582200308564232956 rfl
  have hBridge13 : q11EdgeS001G017082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082P05AtanIndex]
theorem q11EdgeS001G017082P05AtanRatio_exact : (q11EdgeS001G017082P05AtanReduced - (q11EdgeS001G017082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082P05AtanReduced * ((q11EdgeS001G017082P05AtanIndex : Rat) / 4)) = q11EdgeS001G017082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G017082P05AtanReduced = N3.frac (63161866862500000000) (955877135208564232957) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (955877135208564232957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (955877135208564232957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((63161866862500000000 : Int) * 1 - (0 : Int) * 955877135208564232957) * (955877135208564232957 : Int) = (63161866862500000000 : Int) * 955877135208564232957 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082P05AtanReduced - ((q11EdgeS001G017082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (63161866862500000000) (955877135208564232957) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (955877135208564232957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63161866862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 955877135208564232957 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082P05AtanReduced * ((q11EdgeS001G017082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082P05AtanReduced * ((q11EdgeS001G017082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (955877135208564232957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (955877135208564232957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63161866862500000000 : Int) * 1 * (955877135208564232957 : Int) = (63161866862500000000 : Int) * 955877135208564232957 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P05AtanReduced - ((q11EdgeS001G017082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P05AtanReduced * ((q11EdgeS001G017082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63161866862500000000) (955877135208564232957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082P05AtanRatio = N3.frac (63161866862500000000) (955877135208564232957) := rfl
  have hInt35 : (955877135208564232957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (955877135208564232957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63161866862500000000 : Int) * 955877135208564232957 = (63161866862500000000 : Int) * 955877135208564232957 := rfl
  have hBridge38 : ((q11EdgeS001G017082P05AtanReduced - ((q11EdgeS001G017082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P05AtanReduced * ((q11EdgeS001G017082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082P05AtanDown_exact : rdn q11EdgeS001G017082P05AtanRatio = q11EdgeS001G017082P05AtanDown := by
  have hBridge1 : q11EdgeS001G017082P05AtanRatio = N3.frac (63161866862500000000) (955877135208564232957) := rfl
  have hInt2 : 0 < (955877135208564232957 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (72652859336 : Int) * 955877135208564232957 ≤ (63161866862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551898733254343663448 rfl
  have hInt4 : (63161866862500000000 : Int) * 1099511627776 < ((72652859336 : Int)+1) * 955877135208564232957 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403978401954220569508 rfl
  have hBridge5 : (rdn q11EdgeS001G017082P05AtanRatio) = N3.frac (72652859336) 1099511627776 := root129_rdn_cert (72652859336 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72652859336 : Int) * 137438953472 = (9081607417 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082P05AtanRatio) = q11EdgeS001G017082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082P05AtanUp_exact : rup q11EdgeS001G017082P05AtanRatio = q11EdgeS001G017082P05AtanUp := by
  have hBridge1 : q11EdgeS001G017082P05AtanRatio = N3.frac (63161866862500000000) (955877135208564232957) := rfl
  have hInt2 : 0 < (955877135208564232957 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((72652859337 : Int)-1) * 955877135208564232957 < (63161866862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551898733254343663447 rfl
  have hInt4 : (63161866862500000000 : Int) * 1099511627776 ≤ (72652859337 : Int) * 955877135208564232957 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 403978401954220569509 rfl
  have hBridge5 : (rup q11EdgeS001G017082P05AtanRatio) = N3.frac (72652859337) 1099511627776 := root129_rup_cert (72652859337 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P05AtanUp = N3.frac (72652859337) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72652859337 : Int) * 1099511627776 = (72652859337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082P05AtanRatio) = q11EdgeS001G017082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082P05AtanH0 : Rat := ((8320908608514025295188005854149304213883340520159496800525707158274316047359813386076878115881181936878889055241077 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G017082P05AtanH1 : Rat := ((146664504009382447625534465981153642414099423975946362676189311565239918994015994853880698747 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G017082P05AtanH2 : Rat := ((4656293056004554856250662514075333286416771809626676480898907148814997 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G017082P05AtanH3 : Rat := ((35204849101530261375319209009356001542795746015 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G017082P05AtanH4 : Rat := ((207041844906775804695623 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G017082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P05AtanP1 : Rat := ((82475593276509411889 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G017082P05AtanP2 : Rat := ((6802223486312204507710505217200654548321 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G017082P05AtanP3 : Rat := ((561017417633005265648427899988344347336140825415092642388369 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G017082P05AtanP4 : Rat := ((46270244357737361865664405009370405997942590344353080261327960429075904523919041 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G017082P05AtanP5 : Rat := ((3816165854453451113444536598337235242713188415258858296031938719093978436017248046115881560358878449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G017082P05AtanP6 : Rat := ((314740542887605847563655367463027326449634675722072487875478513930316331816899043095875951100100553893808392712626480161 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G017082P05AtanH6_exact : hsum (-q11EdgeS001G017082P05AtanDown ^ 2) 6 0 = q11EdgeS001G017082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9081607417 : Int) * (9081607417 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05AtanDown ^ 2) = (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) := pow_two q11EdgeS001G017082P05AtanDown
  have hBridge8 : (q11EdgeS001G017082P05AtanDown ^ 2) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P05AtanDown ^ 2)) = N3.frac (-82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082P05AtanH5_exact : hsum (-q11EdgeS001G017082P05AtanDown ^ 2) 5 1 = q11EdgeS001G017082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9081607417 : Int) * (9081607417 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05AtanDown ^ 2) = (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) := pow_two q11EdgeS001G017082P05AtanDown
  have hBridge8 : (q11EdgeS001G017082P05AtanDown ^ 2) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P05AtanDown ^ 2)) = N3.frac (-82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-82475593276509411889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH6)) = q11EdgeS001G017082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P05AtanDown ^ 2) 5 0 q11EdgeS001G017082P05AtanH6 q11EdgeS001G017082P05AtanH5 q11EdgeS001G017082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e192174ede088707 : q11EdgeS001G017082P05AtanH4 = N3.frac (207041844906775804695623) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanH4_exact : hsum (-q11EdgeS001G017082P05AtanDown ^ 2) 4 2 = q11EdgeS001G017082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9081607417 : Int) * (9081607417 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05AtanDown ^ 2) = (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) := pow_two q11EdgeS001G017082P05AtanDown
  have hBridge8 : (q11EdgeS001G017082P05AtanDown ^ 2) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P05AtanDown ^ 2)) = N3.frac (-82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P05AtanH4 = N3.frac (207041844906775804695623) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e192174ede088707
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-82475593276509411889 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-82475593276509411889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH5) = N3.frac (-82475593276509411889) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-82475593276509411889 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207041844906775804695623 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH5)) = N3.frac (207041844906775804695623) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207041844906775804695623 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207041844906775804695623 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH5)) = q11EdgeS001G017082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P05AtanDown ^ 2) 4 1 q11EdgeS001G017082P05AtanH5 q11EdgeS001G017082P05AtanH4 q11EdgeS001G017082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_00ee0743922009f5 : q11EdgeS001G017082P05AtanH3 = N3.frac (35204849101530261375319209009356001542795746015) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanH3_exact : hsum (-q11EdgeS001G017082P05AtanDown ^ 2) 3 3 = q11EdgeS001G017082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9081607417 : Int) * (9081607417 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05AtanDown ^ 2) = (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) := pow_two q11EdgeS001G017082P05AtanDown
  have hBridge8 : (q11EdgeS001G017082P05AtanDown ^ 2) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P05AtanDown ^ 2)) = N3.frac (-82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P05AtanH3 = N3.frac (35204849101530261375319209009356001542795746015) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_00ee0743922009f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P05AtanH4 = N3.frac (207041844906775804695623) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e192174ede088707
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-82475593276509411889 : Int) * (207041844906775804695623 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-17075898991749382981909819217000440382461847 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH4) = N3.frac (-17075898991749382981909819217000440382461847) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-17075898991749382981909819217000440382461847 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35204849101530261375319209009356001542795746015 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH4)) = N3.frac (35204849101530261375319209009356001542795746015) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35204849101530261375319209009356001542795746015 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35204849101530261375319209009356001542795746015 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH4)) = q11EdgeS001G017082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P05AtanDown ^ 2) 3 2 q11EdgeS001G017082P05AtanH4 q11EdgeS001G017082P05AtanH3 q11EdgeS001G017082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4390d039184e3c60 : q11EdgeS001G017082P05AtanH2 = N3.frac (4656293056004554856250662514075333286416771809626676480898907148814997) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanH2_exact : hsum (-q11EdgeS001G017082P05AtanDown ^ 2) 2 4 = q11EdgeS001G017082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9081607417 : Int) * (9081607417 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05AtanDown ^ 2) = (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) := pow_two q11EdgeS001G017082P05AtanDown
  have hBridge8 : (q11EdgeS001G017082P05AtanDown ^ 2) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P05AtanDown ^ 2)) = N3.frac (-82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P05AtanH2 = N3.frac (4656293056004554856250662514075333286416771809626676480898907148814997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4390d039184e3c60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P05AtanH3 = N3.frac (35204849101530261375319209009356001542795746015) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_00ee0743922009f5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-82475593276509411889 : Int) * (35204849101530261375319209009356001542795746015 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2903540815858697635079569950163545558172692315695540290458665372335 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH3) = N3.frac (-2903540815858697635079569950163545558172692315695540290458665372335) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2903540815858697635079569950163545558172692315695540290458665372335 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4656293056004554856250662514075333286416771809626676480898907148814997 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH3)) = N3.frac (4656293056004554856250662514075333286416771809626676480898907148814997) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4656293056004554856250662514075333286416771809626676480898907148814997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4656293056004554856250662514075333286416771809626676480898907148814997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH3)) = q11EdgeS001G017082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P05AtanDown ^ 2) 2 3 q11EdgeS001G017082P05AtanH3 q11EdgeS001G017082P05AtanH2 q11EdgeS001G017082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_43b15159131e461d : q11EdgeS001G017082P05AtanH1 = N3.frac (146664504009382447625534465981153642414099423975946362676189311565239918994015994853880698747) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanH1_exact : hsum (-q11EdgeS001G017082P05AtanDown ^ 2) 1 5 = q11EdgeS001G017082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9081607417 : Int) * (9081607417 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05AtanDown ^ 2) = (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) := pow_two q11EdgeS001G017082P05AtanDown
  have hBridge8 : (q11EdgeS001G017082P05AtanDown ^ 2) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P05AtanDown ^ 2)) = N3.frac (-82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P05AtanH1 = N3.frac (146664504009382447625534465981153642414099423975946362676189311565239918994015994853880698747) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_43b15159131e461d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P05AtanH2 = N3.frac (4656293056004554856250662514075333286416771809626676480898907148814997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4390d039184e3c60
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-82475593276509411889 : Int) * (4656293056004554856250662514075333286416771809626676480898907148814997 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-384030532263266726968957150898343586803450691813410416607077122529481082649873623733299333 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH2) = N3.frac (-384030532263266726968957150898343586803450691813410416607077122529481082649873623733299333) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-384030532263266726968957150898343586803450691813410416607077122529481082649873623733299333 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146664504009382447625534465981153642414099423975946362676189311565239918994015994853880698747 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH2)) = N3.frac (146664504009382447625534465981153642414099423975946362676189311565239918994015994853880698747) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146664504009382447625534465981153642414099423975946362676189311565239918994015994853880698747 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146664504009382447625534465981153642414099423975946362676189311565239918994015994853880698747 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH2)) = q11EdgeS001G017082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P05AtanDown ^ 2) 1 4 q11EdgeS001G017082P05AtanH2 q11EdgeS001G017082P05AtanH1 q11EdgeS001G017082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_03c5cc44e443b036 : q11EdgeS001G017082P05AtanH0 = N3.frac (8320908608514025295188005854149304213883340520159496800525707158274316047359813386076878115881181936878889055241077) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanH0_exact : hsum (-q11EdgeS001G017082P05AtanDown ^ 2) 0 6 = q11EdgeS001G017082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9081607417 : Int) * (9081607417 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P05AtanDown ^ 2) = (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) := pow_two q11EdgeS001G017082P05AtanDown
  have hBridge8 : (q11EdgeS001G017082P05AtanDown ^ 2) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P05AtanDown ^ 2)) = N3.frac (-82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P05AtanH0 = N3.frac (8320908608514025295188005854149304213883340520159496800525707158274316047359813386076878115881181936878889055241077) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_03c5cc44e443b036
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P05AtanH1 = N3.frac (146664504009382447625534465981153642414099423975946362676189311565239918994015994853880698747) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_43b15159131e461d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-82475593276509411889 : Int) * (146664504009382447625534465981153642414099423975946362676189311565239918994015994853880698747 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-12096241980778810680333620154749853169961272575047431923074375277406727190835708683280122227718984470901349203083 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH1) = N3.frac (-12096241980778810680333620154749853169961272575047431923074375277406727190835708683280122227718984470901349203083) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-12096241980778810680333620154749853169961272575047431923074375277406727190835708683280122227718984470901349203083 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8320908608514025295188005854149304213883340520159496800525707158274316047359813386076878115881181936878889055241077 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH1)) = N3.frac (8320908608514025295188005854149304213883340520159496800525707158274316047359813386076878115881181936878889055241077) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8320908608514025295188005854149304213883340520159496800525707158274316047359813386076878115881181936878889055241077 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8320908608514025295188005854149304213883340520159496800525707158274316047359813386076878115881181936878889055241077 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P05AtanDown ^ 2)) * q11EdgeS001G017082P05AtanH1)) = q11EdgeS001G017082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P05AtanDown ^ 2) 0 5 q11EdgeS001G017082P05AtanH1 q11EdgeS001G017082P05AtanH0 q11EdgeS001G017082P05AtanH1_exact hBridge33
theorem q11EdgeS001G017082P05AtanP0_exact : (q11EdgeS001G017082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G017082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7933bf0d9b1ae7a7 : q11EdgeS001G017082P05AtanP1 = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanP1_exact : (q11EdgeS001G017082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G017082P05AtanP1 = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7933bf0d9b1ae7a7
  have hBridge2 : q11EdgeS001G017082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9081607417 : Int) * (9081607417 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P05AtanDown ^ 2) = (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) := pow_two q11EdgeS001G017082P05AtanDown
  have hBridge10 : (q11EdgeS001G017082P05AtanDown ^ 2) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (82475593276509411889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P05AtanP0 * (q11EdgeS001G017082P05AtanDown ^ 2)) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82475593276509411889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (82475593276509411889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P05AtanP0 * (q11EdgeS001G017082P05AtanDown ^ 2)) = q11EdgeS001G017082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P05AtanDown ^ 2) 0 q11EdgeS001G017082P05AtanP0 q11EdgeS001G017082P05AtanP1 q11EdgeS001G017082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b36edfb1b7fe6986 : q11EdgeS001G017082P05AtanP2 = N3.frac (6802223486312204507710505217200654548321) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanP2_exact : (q11EdgeS001G017082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G017082P05AtanP2 = N3.frac (6802223486312204507710505217200654548321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b36edfb1b7fe6986
  have hBridge2 : q11EdgeS001G017082P05AtanP1 = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7933bf0d9b1ae7a7
  have hBridge3 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9081607417 : Int) * (9081607417 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P05AtanDown ^ 2) = (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) := pow_two q11EdgeS001G017082P05AtanDown
  have hBridge10 : (q11EdgeS001G017082P05AtanDown ^ 2) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82475593276509411889 : Int) * (82475593276509411889 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (6802223486312204507710505217200654548321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P05AtanP1 * (q11EdgeS001G017082P05AtanDown ^ 2)) = N3.frac (6802223486312204507710505217200654548321) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6802223486312204507710505217200654548321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (6802223486312204507710505217200654548321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P05AtanP1 * (q11EdgeS001G017082P05AtanDown ^ 2)) = q11EdgeS001G017082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P05AtanDown ^ 2) 1 q11EdgeS001G017082P05AtanP1 q11EdgeS001G017082P05AtanP2 q11EdgeS001G017082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_255d7dcfd508193f : q11EdgeS001G017082P05AtanP3 = N3.frac (561017417633005265648427899988344347336140825415092642388369) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanP3_exact : (q11EdgeS001G017082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G017082P05AtanP3 = N3.frac (561017417633005265648427899988344347336140825415092642388369) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_255d7dcfd508193f
  have hBridge2 : q11EdgeS001G017082P05AtanP2 = N3.frac (6802223486312204507710505217200654548321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b36edfb1b7fe6986
  have hBridge3 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9081607417 : Int) * (9081607417 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P05AtanDown ^ 2) = (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) := pow_two q11EdgeS001G017082P05AtanDown
  have hBridge10 : (q11EdgeS001G017082P05AtanDown ^ 2) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6802223486312204507710505217200654548321 : Int) * (82475593276509411889 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (561017417633005265648427899988344347336140825415092642388369 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P05AtanP2 * (q11EdgeS001G017082P05AtanDown ^ 2)) = N3.frac (561017417633005265648427899988344347336140825415092642388369) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (561017417633005265648427899988344347336140825415092642388369 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (561017417633005265648427899988344347336140825415092642388369 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P05AtanP2 * (q11EdgeS001G017082P05AtanDown ^ 2)) = q11EdgeS001G017082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P05AtanDown ^ 2) 2 q11EdgeS001G017082P05AtanP2 q11EdgeS001G017082P05AtanP3 q11EdgeS001G017082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2296bf40cffb68f7 : q11EdgeS001G017082P05AtanP4 = N3.frac (46270244357737361865664405009370405997942590344353080261327960429075904523919041) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanP4_exact : (q11EdgeS001G017082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G017082P05AtanP4 = N3.frac (46270244357737361865664405009370405997942590344353080261327960429075904523919041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2296bf40cffb68f7
  have hBridge2 : q11EdgeS001G017082P05AtanP3 = N3.frac (561017417633005265648427899988344347336140825415092642388369) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_255d7dcfd508193f
  have hBridge3 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9081607417 : Int) * (9081607417 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P05AtanDown ^ 2) = (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) := pow_two q11EdgeS001G017082P05AtanDown
  have hBridge10 : (q11EdgeS001G017082P05AtanDown ^ 2) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (561017417633005265648427899988344347336140825415092642388369 : Int) * (82475593276509411889 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (46270244357737361865664405009370405997942590344353080261327960429075904523919041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P05AtanP3 * (q11EdgeS001G017082P05AtanDown ^ 2)) = N3.frac (46270244357737361865664405009370405997942590344353080261327960429075904523919041) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46270244357737361865664405009370405997942590344353080261327960429075904523919041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (46270244357737361865664405009370405997942590344353080261327960429075904523919041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P05AtanP3 * (q11EdgeS001G017082P05AtanDown ^ 2)) = q11EdgeS001G017082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P05AtanDown ^ 2) 3 q11EdgeS001G017082P05AtanP3 q11EdgeS001G017082P05AtanP4 q11EdgeS001G017082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_80b232c914dc1ba1 : q11EdgeS001G017082P05AtanP5 = N3.frac (3816165854453451113444536598337235242713188415258858296031938719093978436017248046115881560358878449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanP5_exact : (q11EdgeS001G017082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G017082P05AtanP5 = N3.frac (3816165854453451113444536598337235242713188415258858296031938719093978436017248046115881560358878449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_80b232c914dc1ba1
  have hBridge2 : q11EdgeS001G017082P05AtanP4 = N3.frac (46270244357737361865664405009370405997942590344353080261327960429075904523919041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2296bf40cffb68f7
  have hBridge3 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9081607417 : Int) * (9081607417 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P05AtanDown ^ 2) = (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) := pow_two q11EdgeS001G017082P05AtanDown
  have hBridge10 : (q11EdgeS001G017082P05AtanDown ^ 2) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46270244357737361865664405009370405997942590344353080261327960429075904523919041 : Int) * (82475593276509411889 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (3816165854453451113444536598337235242713188415258858296031938719093978436017248046115881560358878449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P05AtanP4 * (q11EdgeS001G017082P05AtanDown ^ 2)) = N3.frac (3816165854453451113444536598337235242713188415258858296031938719093978436017248046115881560358878449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3816165854453451113444536598337235242713188415258858296031938719093978436017248046115881560358878449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (3816165854453451113444536598337235242713188415258858296031938719093978436017248046115881560358878449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P05AtanP4 * (q11EdgeS001G017082P05AtanDown ^ 2)) = q11EdgeS001G017082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P05AtanDown ^ 2) 4 q11EdgeS001G017082P05AtanP4 q11EdgeS001G017082P05AtanP5 q11EdgeS001G017082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9a1289240ca29709 : q11EdgeS001G017082P05AtanP6 = N3.frac (314740542887605847563655367463027326449634675722072487875478513930316331816899043095875951100100553893808392712626480161) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanP6_exact : (q11EdgeS001G017082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G017082P05AtanP6 = N3.frac (314740542887605847563655367463027326449634675722072487875478513930316331816899043095875951100100553893808392712626480161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9a1289240ca29709
  have hBridge2 : q11EdgeS001G017082P05AtanP5 = N3.frac (3816165854453451113444536598337235242713188415258858296031938719093978436017248046115881560358878449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_80b232c914dc1ba1
  have hBridge3 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9081607417 : Int) * (9081607417 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82475593276509411889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P05AtanDown ^ 2) = (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanDown) := pow_two q11EdgeS001G017082P05AtanDown
  have hBridge10 : (q11EdgeS001G017082P05AtanDown ^ 2) = N3.frac (82475593276509411889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3816165854453451113444536598337235242713188415258858296031938719093978436017248046115881560358878449 : Int) * (82475593276509411889 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (314740542887605847563655367463027326449634675722072487875478513930316331816899043095875951100100553893808392712626480161 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P05AtanP5 * (q11EdgeS001G017082P05AtanDown ^ 2)) = N3.frac (314740542887605847563655367463027326449634675722072487875478513930316331816899043095875951100100553893808392712626480161) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (314740542887605847563655367463027326449634675722072487875478513930316331816899043095875951100100553893808392712626480161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (314740542887605847563655367463027326449634675722072487875478513930316331816899043095875951100100553893808392712626480161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P05AtanP5 * (q11EdgeS001G017082P05AtanDown ^ 2)) = q11EdgeS001G017082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P05AtanDown ^ 2) 5 q11EdgeS001G017082P05AtanP5 q11EdgeS001G017082P05AtanP6 q11EdgeS001G017082P05AtanP5_exact hBridge19
def q11EdgeS001G017082P05AtanSeries : QI := ⟨((18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223 : Rat) / (45045 * 2 ^ 481)), ((18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G017082P05AtanShifted : QI := ⟨((18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223 : Rat) / (45045 * 2 ^ 481)), ((18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G017082P05AtanPositive : QI := ⟨((8072120894897964644417673802288300254514757902672551567543109032825043117569470343884841981265951303356540333719616777285281161793616705989309506060871689166919139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8072120894902843729539233207171740881854482512936432673633693128045087011773774749368503259090188294599504043165212438917200251561257786282230793786219883444038173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G017082P05AtanValue : QI := ⟨((1654561430187 : Rat) / 1099511627776), ((1654561430189 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_957d014dac3960e1 : q11EdgeS001G017082P05AtanSeries.lo = N3.frac (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a6a61cb8b29afa6 : q11EdgeS001G017082P05AtanSeries.hi = N3.frac (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanSeries_exact : atser q11EdgeS001G017082P05AtanRatio = q11EdgeS001G017082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082P05AtanRatio q11EdgeS001G017082P05AtanDown q11EdgeS001G017082P05AtanUp q11EdgeS001G017082P05AtanH0 q11EdgeS001G017082P05AtanP6 q11EdgeS001G017082P05AtanSeries
    q11EdgeS001G017082P05AtanDown_exact q11EdgeS001G017082P05AtanUp_exact q11EdgeS001G017082P05AtanH0_exact q11EdgeS001G017082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P05AtanDown = N3.frac (9081607417) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G017082P05AtanUp = N3.frac (72652859337) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082P05AtanH0 = N3.frac (8320908608514025295188005854149304213883340520159496800525707158274316047359813386076878115881181936878889055241077) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_03c5cc44e443b036
  have hBridge7 : q11EdgeS001G017082P05AtanP6 = N3.frac (314740542887605847563655367463027326449634675722072487875478513930316331816899043095875951100100553893808392712626480161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9a1289240ca29709
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (9081607417 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9081607417 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9081607417 : Int) * (8320908608514025295188005854149304213883340520159496800525707158274316047359813386076878115881181936878889055241077 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (75567225335260121469305008374481741374192299640617124166642031627754021536305004514731660829391527368685744674797487606268109 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanH0) = N3.frac (75567225335260121469305008374481741374192299640617124166642031627754021536305004514731660829391527368685744674797487606268109) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9081607417 : Int) * (314740542887605847563655367463027326449634675722072487875478513930316331816899043095875951100100553893808392712626480161 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2858350048718687862606663964784089441158682547977963336501588244533698620184583435719709679622602499687818529635837391780740954137 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanP6) = N3.frac (2858350048718687862606663964784089441158682547977963336501588244533698620184583435719709679622602499687818529635837391780740954137) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2858350048718687862606663964784089441158682547977963336501588244533698620184583435719709679622602499687818529635837391780740954137 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2858350048718687862606663964784089441158682547977963336501588244533698620184583435719709679622602499687818529635837391780740954137 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanP6) / (13 : Rat)) = N3.frac (2858350048718687862606663964784089441158682547977963336501588244533698620184583435719709679622602499687818529635837391780740954137) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((75567225335260121469305008374481741374192299640617124166642031627754021536305004514731660829391527368685744674797487606268109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2858350048718687862606663964784089441158682547977963336501588244533698620184583435719709679622602499687818529635837391780740954137 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanH0) - ((q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanP6) / (13 : Rat))) = N3.frac (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((75567225335260121469305008374481741374192299640617124166642031627754021536305004514731660829391527368685744674797487606268109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2858350048718687862606663964784089441158682547977963336501588244533698620184583435719709679622602499687818529635837391780740954137 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18556518870587904786738431932241176589233832096099865859002550834765266101180412393365641693896269090456540924220303434324977669640535436606896769633 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanH0) + ((q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanP6) / (13 : Rat))) = N3.frac (18556518870587904786738431932241176589233832096099865859002550834765266101180412393365641693896269090456540924220303434324977669640535436606896769633) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((72652859337 : Int) * 137438953472 - (9081607417 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G017082P05AtanUp - q11EdgeS001G017082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18556518870587904786738431932241176589233832096099865859002550834765266101180412393365641693896269090456540924220303434324977669640535436606896769633 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanH0) + ((q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P05AtanUp - q11EdgeS001G017082P05AtanDown)) = N3.frac (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082P05AtanSeries.lo = N3.frac (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_957d014dac3960e1
  have hBridge52 : q11EdgeS001G017082P05AtanSeries.hi = N3.frac (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7a6a61cb8b29afa6
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanH0) - ((q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanP6) / (13 : Rat))) = q11EdgeS001G017082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanH0) + ((q11EdgeS001G017082P05AtanDown * q11EdgeS001G017082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P05AtanUp - q11EdgeS001G017082P05AtanDown)) = q11EdgeS001G017082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4c9cbfb630ef2cc3 : q11EdgeS001G017082P05AtanShifted.lo = N3.frac (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6acf2aa2b5c0aeb5 : q11EdgeS001G017082P05AtanShifted.hi = N3.frac (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanShifted_exact : atanS q11EdgeS001G017082P05AtanReduced = q11EdgeS001G017082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082P05AtanReduced q11EdgeS001G017082P05AtanRatio q11EdgeS001G017082P05AtanIndex q11EdgeS001G017082P05AtanSeries q11EdgeS001G017082P05AtanShifted
    q11EdgeS001G017082P05AtanIndex_exact q11EdgeS001G017082P05AtanRatio_exact q11EdgeS001G017082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P05AtanSeries.lo = N3.frac (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_957d014dac3960e1
  have hBridge5 : q11EdgeS001G017082P05AtanSeries.hi = N3.frac (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7a6a61cb8b29afa6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082P05AtanSeries.lo) = N3.frac (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082P05AtanSeries.hi) = N3.frac (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082P05AtanShifted.lo = N3.frac (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4c9cbfb630ef2cc3
  have hBridge17 : q11EdgeS001G017082P05AtanShifted.hi = N3.frac (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6acf2aa2b5c0aeb5
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082P05AtanSeries.lo) = q11EdgeS001G017082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082P05AtanSeries.hi) = q11EdgeS001G017082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d6ddce35e50e77ed : q11EdgeS001G017082P05AtanPositive.lo = N3.frac (8072120894897964644417673802288300254514757902672551567543109032825043117569470343884841981265951303356540333719616777285281161793616705989309506060871689166919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_165bca3a1b38f28a : q11EdgeS001G017082P05AtanPositive.hi = N3.frac (8072120894902843729539233207171740881854482512936432673633693128045087011773774749368503259090188294599504043165212438917200251561257786282230793786219883444038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G017082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P05AtanPositive_exact : atanP q11EdgeS001G017082P05AtanMagnitude = q11EdgeS001G017082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082P05AtanMagnitude q11EdgeS001G017082P05AtanReduced q11EdgeS001G017082P05AtanShifted q11EdgeS001G017082P05AtanPositive
    q11EdgeS001G017082P05AtanReduced_exact q11EdgeS001G017082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P05AtanMagnitude = N3.frac (955877135208564232957) (63161866862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63161866862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63161866862499999999 rfl
  have hInt7 : (1 : Int) * 63161866862500000000 < (955877135208564232957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892715268346064232956 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082P05AtanShifted.lo = N3.frac (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4c9cbfb630ef2cc3
  have hBridge24 : q11EdgeS001G017082P05AtanShifted.hi = N3.frac (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6acf2aa2b5c0aeb5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (18556518870843689554987616403997381987095669316802676601910052725588545210728005336592735517773052495764364985241276463901182825773473453250341669473 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8072120894897964644417673802288300254514757902672551567543109032825043117569470343884841981265951303356540333719616777285281161793616705989309506060871689166919139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P05AtanShifted.hi) = N3.frac (8072120894897964644417673802288300254514757902672551567543109032825043117569470343884841981265951303356540333719616777285281161793616705989309506060871689166919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (18556518870587884978372594311734288725052556142360038629332493347479344145173877774834203814733059552868461139584980597742567293287410396072084600223 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8072120894902843729539233207171740881854482512936432673633693128045087011773774749368503259090188294599504043165212438917200251561257786282230793786219883444038173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P05AtanShifted.lo) = N3.frac (8072120894902843729539233207171740881854482512936432673633693128045087011773774749368503259090188294599504043165212438917200251561257786282230793786219883444038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082P05AtanPositive.lo = N3.frac (8072120894897964644417673802288300254514757902672551567543109032825043117569470343884841981265951303356540333719616777285281161793616705989309506060871689166919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6ddce35e50e77ed
  have hBridge46 : q11EdgeS001G017082P05AtanPositive.hi = N3.frac (8072120894902843729539233207171740881854482512936432673633693128045087011773774749368503259090188294599504043165212438917200251561257786282230793786219883444038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_165bca3a1b38f28a
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8072120894897964644417673802288300254514757902672551567543109032825043117569470343884841981265951303356540333719616777285281161793616705989309506060871689166919139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8072120894897964644417673802288300254514757902672551567543109032825043117569470343884841981265951303356540333719616777285281161793616705989309506060871689166919139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P05AtanShifted.hi) = q11EdgeS001G017082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8072120894902843729539233207171740881854482512936432673633693128045087011773774749368503259090188294599504043165212438917200251561257786282230793786219883444038173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8072120894902843729539233207171740881854482512936432673633693128045087011773774749368503259090188294599504043165212438917200251561257786282230793786219883444038173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P05AtanShifted.lo) = q11EdgeS001G017082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082P05AtanValue_exact : atanI q11EdgeS001G017082P05AtanArgument = q11EdgeS001G017082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082P05AtanArgument q11EdgeS001G017082P05AtanMagnitude q11EdgeS001G017082P05AtanPositive q11EdgeS001G017082P05AtanValue
    q11EdgeS001G017082P05AtanMagnitude_exact q11EdgeS001G017082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P05AtanArgument = N3.frac (955877135208564232957) (63161866862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63161866862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63161866862499999999 rfl
  have hInt7 : (0 : Int) * 63161866862500000000 ≤ (955877135208564232957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 955877135208564232957 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P05AtanPositive.lo = N3.frac (8072120894897964644417673802288300254514757902672551567543109032825043117569470343884841981265951303356540333719616777285281161793616705989309506060871689166919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6ddce35e50e77ed
  have hBridge10 : q11EdgeS001G017082P05AtanPositive.hi = N3.frac (8072120894902843729539233207171740881854482512936432673633693128045087011773774749368503259090188294599504043165212438917200251561257786282230793786219883444038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_165bca3a1b38f28a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1654561430187 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8072120894897964644417673802288300254514757902672551567543109032825043117569470343884841981265951303356540333719616777285281161793616705989309506060871689166919139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 113270616878493298895726480649220035746232898583065925410229600590378392913986265910446592368556230496285255207272781316491044107169537127447097393967892858404864 rfl
  have hInt13 : (8072120894897964644417673802288300254514757902672551567543109032825043117569470343884841981265951303356540333719616777285281161793616705989309506060871689166919139 : Int) * 1099511627776 < ((1654561430187 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5250924766154643834228970144718256474967176652516468128027984710869157967831876403397994127712582221686271054010705174628541230691168048765109702606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G017082P05AtanPositive.lo) = N3.frac (1654561430187) 1099511627776 := root129_rdn_cert (1654561430187 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1654561430189 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8072120894902843729539233207171740881854482512936432673633693128045087011773774749368503259090188294599504043165212438917200251561257786282230793786219883444038173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 113686057908800260644677569032958303839935204472998113978658307875511211316475749348991739031103457335721380824361774518768573905831908374531803411404597911093247 rfl
  have hInt17 : (8072120894902843729539233207171740881854482512936432673633693128045087011773774749368503259090188294599504043165212438917200251561257786282230793786219883444038173 : Int) * 1099511627776 ≤ (1654561430189 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5250509325124336872480019056334518206873474346626535939459556003584025149429386919959448981050034994846834928393616181426263700892505677518024996588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G017082P05AtanPositive.hi) = N3.frac (1654561430189) 1099511627776 := root129_rup_cert (1654561430189 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082P05AtanValue.lo = N3.frac (1654561430187) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G017082P05AtanValue.hi = N3.frac (1654561430189) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1654561430187 : Int) * 1099511627776 = (1654561430187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082P05AtanPositive.lo) = q11EdgeS001G017082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1654561430189 : Int) * 1099511627776 = (1654561430189 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082P05AtanPositive.hi) = q11EdgeS001G017082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082P05 : EV := ⟨⟨((-398985021871 : Rat) / 549755813888), ((-199492510935 : Rat) / 274877906944)⟩, ⟨((467413917455 : Rat) / 1099511627776), ((934827834911 : Rat) / 2199023255552)⟩, ⟨((1654561430187 : Rat) / 1099511627776), ((1654561430189 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G017082P05AtU_exact : edge q11EdgeS001G017082P05U q11EdgeS001G017082Y = q11EdgeS001G017082P05 := by
  refine q11Edge082_exact q11EdgeS001G017082P05U q11EdgeS001G017082Y q11EdgeS001G017082P05LogArgument q11EdgeS001G017082P05AtanArgument q11EdgeS001G017082P05LogValue q11EdgeS001G017082P05AtanValue q11EdgeS001G017082P05
    q11EdgeS001G017082P05LogArgument_exact q11EdgeS001G017082P05AtanArgument_exact q11EdgeS001G017082P05LogValue_exact q11EdgeS001G017082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P05U = N3.frac (955877135208564232957) (626217191564022402500) := rfl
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
  have hInt18 : (0 : Int) * 626217191564022402500 ≤ (955877135208564232957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 955877135208564232957 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082P05LogValue.lo = N3.frac (467413917455) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G017082P05LogValue.hi = N3.frac (934827834911) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (467413917455 : Int) * (1099511627776 : Int) = (467413917455 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.lo) = N3.frac (467413917455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (934827834911 : Int) * (2199023255552 : Int) = (934827834911 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.hi) = N3.frac (934827834911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082P05AtanValue.lo = N3.frac (1654561430187) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G017082P05AtanValue.hi = N3.frac (1654561430189) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((467413917455 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-632097710321 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.lo) - (1 : Rat)) = N3.frac (-632097710321) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688533083637873487090905251840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (955877135208564232957 : Int) * (-632097710321 : Int) * (688533083637873487090905251840000 : Int) = (-604207748513530384441975347249197 : Int) * 626217191564022402500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.lo) - (1 : Rat))) = N3.frac (-604207748513530384441975347249197) (688533083637873487090905251840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (1654561430187 : Int) * (4303331772736709294318157824 : Int) = (653157429808118015489296875 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082P05AtanValue.lo) = N3.frac (653157429808118015489296875) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688533083637873487090905251840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688533083637873487090905251840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-604207748513530384441975347249197 : Int) * 4303331772736709294318157824 + (653157429808118015489296875 : Int) * 688533083637873487090905251840000) * (688533083637873487090905251840000 : Int) = (-499702559744231501963687847249197 : Int) * 688533083637873487090905251840000 * 4303331772736709294318157824 := rfl
  have hBridge57 : ((q11EdgeS001G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P05AtanValue.lo)) = N3.frac (-499702559744231501963687847249197) (688533083637873487090905251840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((934827834911 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1264195420641 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1264195420641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626217191564022402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (955877135208564232957 : Int) * (-1264195420641 : Int) * (1377066167275746974181810503680000 : Int) = (-1208415497026104891748742130265437 : Int) * 626217191564022402500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1208415497026104891748742130265437) (1377066167275746974181810503680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (1654561430189 : Int) * (4303331772736709294318157824 : Int) = (653157429808907538825078125 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082P05AtanValue.hi) = N3.frac (653157429808907538825078125) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1208415497026104891748742130265437 : Int) * 4303331772736709294318157824 + (653157429808907538825078125 : Int) * 1377066167275746974181810503680000) * (1377066167275746974181810503680000 : Int) = (-999405119487254479324717130265437 : Int) * 1377066167275746974181810503680000 * 4303331772736709294318157824 := rfl
  have hBridge77 : ((q11EdgeS001G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P05AtanValue.hi)) = N3.frac (-999405119487254479324717130265437) (1377066167275746974181810503680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688533083637873487090905251840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-797970043742 : Int) * 688533083637873487090905251840000 ≤ (-499702559744231501963687847249197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114182031519970768228488606384128 rfl
  have hInt80 : (-499702559744231501963687847249197 : Int) * 1099511627776 < ((-797970043742 : Int)+1) * 688533083637873487090905251840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574351052117902718862416645455871 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P05AtanValue.lo))) = N3.frac (-797970043742) 1099511627776 := root129_rdn_cert (-797970043742 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377066167275746974181810503680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-797970043740 : Int)-1) * 1377066167275746974181810503680000 < (-999405119487254479324717130265437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180084748840656139200770644901887 rfl
  have hInt84 : (-999405119487254479324717130265437 : Int) * 1099511627776 ≤ (-797970043740 : Int) * 1377066167275746974181810503680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1196981418435090834981039858778112 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P05AtanValue.hi))) = N3.frac (-797970043740) 1099511627776 := root129_rup_cert (-797970043740 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082P05.g.lo = N3.frac (-398985021871) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-797970043742 : Int) * 549755813888 = (-398985021871 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P05AtanValue.lo))) = q11EdgeS001G017082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082P05.g.hi = N3.frac (-199492510935) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-797970043740 : Int) * 274877906944 = (-199492510935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P05AtanValue.hi))) = q11EdgeS001G017082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082P05.l.lo = N3.frac (467413917455) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (467413917455 : Int) * 1099511627776 = (467413917455 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.lo) = q11EdgeS001G017082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082P05.l.hi = N3.frac (934827834911) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (934827834911 : Int) * 2199023255552 = (934827834911 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P05LogValue.hi) = q11EdgeS001G017082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082P05.a.lo = N3.frac (1654561430187) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1654561430187 : Int) * 1099511627776 = (1654561430187 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G017082P05AtanValue.lo = q11EdgeS001G017082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082P05.a.hi = N3.frac (1654561430189) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1654561430189 : Int) * 1099511627776 = (1654561430189 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G017082P05AtanValue.hi = q11EdgeS001G017082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082P05_exact : edge (q11EdgeS001G017082X - pinnedEdge 5) q11EdgeS001G017082Y = q11EdgeS001G017082P05 := by
  rw [q11EdgeS001G017082P05U_exact]
  exact q11EdgeS001G017082P05AtU_exact

end Li2Lean.P0.Q11Data
end
