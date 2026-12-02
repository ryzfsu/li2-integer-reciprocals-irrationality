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
def q11EdgeS001G017082F01U : Rat := ((4886285930346234877789 : Rat) / 1252434383128044805000)
def q11EdgeS001G017082F01LogArgument : Rat := ((23891747878801794826126824008137563765528521 : Rat) / 1568591884041326121709456102087488025000000)
def q11EdgeS001G017082F01AtanArgument : Rat := ((4886285930346234877789 : Rat) / 126323733725000000000)
theorem q11EdgeS001G017082F01U_exact : q11EdgeS001G017082X + frequencyEdge 1 = q11EdgeS001G017082F01U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 2 + (3 : Int) * 1252434383128044805000) * (1252434383128044805000 : Int) = (4886285930346234877789 : Int) * 1252434383128044805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G017082X + frequencyEdge 1) = N3.frac (4886285930346234877789) (1252434383128044805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082F01U = N3.frac (4886285930346234877789) (1252434383128044805000) := rfl
  have hInt9 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4886285930346234877789 : Int) * 1252434383128044805000 = (4886285930346234877789 : Int) * 1252434383128044805000 := rfl
  have hBridge12 : (q11EdgeS001G017082X + frequencyEdge 1) = q11EdgeS001G017082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082F01LogArgument_exact : q11EdgeS001G017082F01U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082F01LogArgument := by
  have hBridge1 : q11EdgeS001G017082F01U = N3.frac (4886285930346234877789) (1252434383128044805000) := rfl
  have hInt2 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4886285930346234877789 : Int) * (4886285930346234877789 : Int) * (1568591884041326121709456102087488025000000 : Int) = (23875790193099570123751199008137563765528521 : Int) * 1252434383128044805000 * 1252434383128044805000 := rfl
  have hBridge6 : (q11EdgeS001G017082F01U * q11EdgeS001G017082F01U) = N3.frac (23875790193099570123751199008137563765528521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01U ^ 2) = (q11EdgeS001G017082F01U * q11EdgeS001G017082F01U) := pow_two q11EdgeS001G017082F01U
  have hBridge8 : (q11EdgeS001G017082F01U ^ 2) = N3.frac (23875790193099570123751199008137563765528521) (1568591884041326121709456102087488025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((23875790193099570123751199008137563765528521 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 1568591884041326121709456102087488025000000) * (1568591884041326121709456102087488025000000 : Int) = (23891747878801794826126824008137563765528521 : Int) * 1568591884041326121709456102087488025000000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082F01U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (23891747878801794826126824008137563765528521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082F01LogArgument = N3.frac (23891747878801794826126824008137563765528521) (1568591884041326121709456102087488025000000) := rfl
  have hInt23 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23891747878801794826126824008137563765528521 : Int) * 1568591884041326121709456102087488025000000 = (23891747878801794826126824008137563765528521 : Int) * 1568591884041326121709456102087488025000000 := rfl
  have hBridge26 : ((q11EdgeS001G017082F01U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082F01AtanArgument_exact : q11EdgeS001G017082F01U / q11EdgeS001G017082Y = q11EdgeS001G017082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G017082F01U = N3.frac (4886285930346234877789) (1252434383128044805000) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4886285930346234877789 : Int) * 250486876625608961 * (126323733725000000000 : Int) = (4886285930346234877789 : Int) * 1252434383128044805000 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082F01U / q11EdgeS001G017082Y) = N3.frac (4886285930346234877789) (126323733725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082F01AtanArgument = N3.frac (4886285930346234877789) (126323733725000000000) := rfl
  have hInt10 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4886285930346234877789 : Int) * 126323733725000000000 = (4886285930346234877789 : Int) * 126323733725000000000 := rfl
  have hBridge13 : (q11EdgeS001G017082F01U / q11EdgeS001G017082Y) = q11EdgeS001G017082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082F01LogK : Int := 4
def q11EdgeS001G017082F01LogDown : Rat := ((261672336387 : Rat) / 274877906944)
def q11EdgeS001G017082F01LogUp : Rat := ((1046689345549 : Rat) / 1099511627776)
def q11EdgeS001G017082F01LogY : Rat := ((-13205570557 : Rat) / 536550243331)
theorem q11EdgeS001G017082F01LogK_exact : logRed q11EdgeS001G017082F01LogArgument = q11EdgeS001G017082F01LogK := by
  have hBridge1 : q11EdgeS001G017082F01LogArgument = N3.frac (23891747878801794826126824008137563765528521) (1568591884041326121709456102087488025000000) := rfl
  have hInt2 : (1568591884041326121709456102087488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14784792560680388689995172803159433386119 : Int) * 23891747878801794826126824008137563765528521 + (225192122880353954338549262335808929235468 : Int) * 1568591884041326121709456102087488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082F01LogArgument.num = (23891747878801794826126824008137563765528521 : Int) ∧ q11EdgeS001G017082F01LogArgument.den = (1568591884041326121709456102087488025000000 : Nat) := N3.canonical hInt2 (-14784792560680388689995172803159433386119) (225192122880353954338549262335808929235468) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23891747878801794826126824008137563765528521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23891747878801794826126824008137563765528521 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23891747878801794826126824008137563765528521 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1568591884041326121709456102087488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1568591884041326121709456102087488025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1568591884041326121709456102087488025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25097470144661217947351297633399808400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23891747878801794826126824008137563765528521 : Int) * 1 * (25097470144661217947351297633399808400000000 : Int) = (23891747878801794826126824008137563765528521 : Int) * 1568591884041326121709456102087488025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082F01LogArgument / pow2z (4 : Int)) = N3.frac (23891747878801794826126824008137563765528521) (25097470144661217947351297633399808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25097470144661217947351297633399808400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25097470144661217947351297633399808399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23891747878801794826126824008137563765528521 : Int) * 3 ≤ (4 : Int) * 25097470144661217947351297633399808400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28714636942239487311024718509186542303414437 rfl
  have hBridge42 : (q11EdgeS001G017082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25097470144661217947351297633399808400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25097470144661217947351297633399808399999999 rfl
  have hInt45 : (2 : Int) * 25097470144661217947351297633399808400000000 ≤ (23891747878801794826126824008137563765528521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21480303347082948583677876757613074496585563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G017082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G017082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23891747878801794826126824008137563765528521 : Int) - (Nat.log2 1568591884041326121709456102087488025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G017082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G017082F01LogDown_exact : rdn (q11EdgeS001G017082F01LogArgument / pow2z q11EdgeS001G017082F01LogK) = q11EdgeS001G017082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G017082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G017082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F01LogArgument = N3.frac (23891747878801794826126824008137563765528521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25097470144661217947351297633399808400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23891747878801794826126824008137563765528521 : Int) * 1 * (25097470144661217947351297633399808400000000 : Int) = (23891747878801794826126824008137563765528521 : Int) * 1568591884041326121709456102087488025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F01LogArgument / pow2z q11EdgeS001G017082F01LogK) = N3.frac (23891747878801794826126824008137563765528521) (25097470144661217947351297633399808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25097470144661217947351297633399808400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046689345548 : Int) * 25097470144661217947351297633399808400000000 ≤ (23891747878801794826126824008137563765528521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9237494255357518652602725542667118463799296 rfl
  have hInt18 : (23891747878801794826126824008137563765528521 : Int) * 1099511627776 < ((1046689345548 : Int)+1) * 25097470144661217947351297633399808400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15859975889303699294748572090732689936200703 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082F01LogArgument / pow2z q11EdgeS001G017082F01LogK)) = N3.frac (1046689345548) 1099511627776 := root129_rdn_cert (1046689345548 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082F01LogDown = N3.frac (261672336387) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046689345548 : Int) * 274877906944 = (261672336387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082F01LogArgument / pow2z q11EdgeS001G017082F01LogK)) = q11EdgeS001G017082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082F01LogUp_exact : rup (q11EdgeS001G017082F01LogArgument / pow2z q11EdgeS001G017082F01LogK) = q11EdgeS001G017082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G017082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G017082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F01LogArgument = N3.frac (23891747878801794826126824008137563765528521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25097470144661217947351297633399808400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23891747878801794826126824008137563765528521 : Int) * 1 * (25097470144661217947351297633399808400000000 : Int) = (23891747878801794826126824008137563765528521 : Int) * 1568591884041326121709456102087488025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F01LogArgument / pow2z q11EdgeS001G017082F01LogK) = N3.frac (23891747878801794826126824008137563765528521) (25097470144661217947351297633399808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25097470144661217947351297633399808400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046689345549 : Int)-1) * 25097470144661217947351297633399808400000000 < (23891747878801794826126824008137563765528521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9237494255357518652602725542667118463799295 rfl
  have hInt18 : (23891747878801794826126824008137563765528521 : Int) * 1099511627776 ≤ (1046689345549 : Int) * 25097470144661217947351297633399808400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15859975889303699294748572090732689936200704 rfl
  have hBridge19 : (rup (q11EdgeS001G017082F01LogArgument / pow2z q11EdgeS001G017082F01LogK)) = N3.frac (1046689345549) 1099511627776 := root129_rup_cert (1046689345549 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082F01LogUp = N3.frac (1046689345549) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046689345549 : Int) * 1099511627776 = (1046689345549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082F01LogArgument / pow2z q11EdgeS001G017082F01LogK)) = q11EdgeS001G017082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082F01LogY_exact : logCoordinate q11EdgeS001G017082F01LogDown = q11EdgeS001G017082F01LogY := by
  have hBridge1 : q11EdgeS001G017082F01LogDown = N3.frac (261672336387) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((261672336387 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-13205570557 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082F01LogDown - (1 : Rat)) = N3.frac (-13205570557) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((261672336387 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (536550243331 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082F01LogDown + (1 : Rat)) = N3.frac (536550243331) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13205570557 : Int) * 274877906944 * (536550243331 : Int) = (-13205570557 : Int) * 274877906944 * (536550243331 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082F01LogDown - (1 : Rat)) / (q11EdgeS001G017082F01LogDown + (1 : Rat))) = N3.frac (-13205570557) (536550243331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082F01LogDown = ((q11EdgeS001G017082F01LogDown - (1 : Rat)) / (q11EdgeS001G017082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082F01LogDown = N3.frac (-13205570557) (536550243331) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt23 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13205570557 : Int) * 536550243331 = (-13205570557 : Int) * 536550243331 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082F01LogDown = q11EdgeS001G017082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082F01LogH0 : Rat := ((6853223807414340986798423370644041326354936337724831560513112135067814278190002253385694698218096253588701835080072507468 : Rat) / 6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465)
def q11EdgeS001G017082F01LogH1 : Rat := ((7936390663422614396311702818001363769247986420757392008854854322486894772290939656686381312279747 : Rat) / 23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065)
def q11EdgeS001G017082F01LogH2 : Rat := ((16541830615913429419852302569570163197209023034729647635084956163181248608 : Rat) / 82673365214260929423810655141116600048408695050990840450852944356980261665)
def q11EdgeS001G017082F01LogH3 : Rat := ((8208833472599850258270025043782896897049905134495 : Rat) / 57434761139685652084055069115326909015983164451653)
def q11EdgeS001G017082F01LogH4 : Rat := ((3168317283647731557343412 : Rat) / 28500730198236975687580539)
def q11EdgeS001G017082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082F01LogP1 : Rat := ((174387093735905290249 : Rat) / 287886163618555309975561)
def q11EdgeS001G017082F01LogP2 : Rat := ((30410858461655418121245308530464934482001 : Rat) / 82878443203009598966890431623848353558417264721)
def q11EdgeS001G017082F01LogP3 : Rat := ((5303261225142051956809279004054364910192968481986714371308249 : Rat) / 23859557060392764624476379550105800879771629163345119899236058977483481)
def q11EdgeS001G017082F01LogP4 : Rat := ((924820312374838943957360802474146788064806899625203273169110117609613538192964001 : Rat) / 6868836347754487994073472321862707024955254592254703951203258081405560579751550564483391207841)
def q11EdgeS001G017082F01LogP5 : Rat := ((161276726502980250186290765833183912050661320221444798832869034863967428939460642084652113125513326249 : Rat) / 1977442944678728410900056320390378640946558422438708782670995736669231947859094721190137159439431898254954587981573801)
def q11EdgeS001G017082F01LogP6 : Rat := ((28124579622095177893984226883249607708060195474399082378393691478876833922409065386432007987083230835145771077387775446001 : Rat) / 569278463118138223537841565046173041701802897145269648936147379797864377590589514098410192286137723796836734082702814314627384589751627877361)
theorem q11EdgeS001G017082F01LogH6_exact : hsum (q11EdgeS001G017082F01LogY ^ 2) 6 0 = q11EdgeS001G017082F01LogH6 := by
  have hBridge1 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt2 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge6 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge8 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082F01LogH5_exact : hsum (q11EdgeS001G017082F01LogY ^ 2) 5 1 = q11EdgeS001G017082F01LogH5 := by
  have hBridge1 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt2 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge6 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge8 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174387093735905290249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 287886163618555309975561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH6)) = q11EdgeS001G017082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F01LogY ^ 2) 5 0 q11EdgeS001G017082F01LogH6 q11EdgeS001G017082F01LogH5 q11EdgeS001G017082F01LogH6_exact hBridge32
theorem q11EdgeS001G017082F01LogH4_exact : hsum (q11EdgeS001G017082F01LogY ^ 2) 4 2 = q11EdgeS001G017082F01LogH4 := by
  have hBridge1 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt2 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge6 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge8 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F01LogH4 = N3.frac (3168317283647731557343412) (28500730198236975687580539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3166747799804108409731171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174387093735905290249 : Int) * (1 : Int) * (3166747799804108409731171 : Int) = (174387093735905290249 : Int) * 287886163618555309975561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH5) = N3.frac (174387093735905290249) (3166747799804108409731171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3166747799804108409731171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28500730198236975687580539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3166747799804108409731171 + (174387093735905290249 : Int) * 9) * (28500730198236975687580539 : Int) = (3168317283647731557343412 : Int) * 9 * 3166747799804108409731171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH5)) = N3.frac (3168317283647731557343412) (28500730198236975687580539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28500730198236975687580539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28500730198236975687580539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3168317283647731557343412 : Int) * 28500730198236975687580539 = (3168317283647731557343412 : Int) * 28500730198236975687580539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH5)) = q11EdgeS001G017082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F01LogY ^ 2) 4 1 q11EdgeS001G017082F01LogH5 q11EdgeS001G017082F01LogH4 q11EdgeS001G017082F01LogH5_exact hBridge32
theorem q11EdgeS001G017082F01LogH3_exact : hsum (q11EdgeS001G017082F01LogY ^ 2) 3 3 = q11EdgeS001G017082F01LogH3 := by
  have hBridge1 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt2 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge6 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge8 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F01LogH3 = N3.frac (8208833472599850258270025043782896897049905134495) (57434761139685652084055069115326909015983164451653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F01LogH4 = N3.frac (3168317283647731557343412) (28500730198236975687580539) := rfl
  have hInt19 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28500730198236975687580539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8204965877097950297722152730760987002283309207379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174387093735905290249 : Int) * (3168317283647731557343412 : Int) * (8204965877097950297722152730760987002283309207379 : Int) = (552513643128565792553187574558556395227989588 : Int) * 287886163618555309975561 * 28500730198236975687580539 := rfl
  have hBridge23 : ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH4) = N3.frac (552513643128565792553187574558556395227989588) (8204965877097950297722152730760987002283309207379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8204965877097950297722152730760987002283309207379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57434761139685652084055069115326909015983164451653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8204965877097950297722152730760987002283309207379 + (552513643128565792553187574558556395227989588 : Int) * 7) * (57434761139685652084055069115326909015983164451653 : Int) = (8208833472599850258270025043782896897049905134495 : Int) * 7 * 8204965877097950297722152730760987002283309207379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH4)) = N3.frac (8208833472599850258270025043782896897049905134495) (57434761139685652084055069115326909015983164451653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57434761139685652084055069115326909015983164451653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57434761139685652084055069115326909015983164451653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8208833472599850258270025043782896897049905134495 : Int) * 57434761139685652084055069115326909015983164451653 = (8208833472599850258270025043782896897049905134495 : Int) * 57434761139685652084055069115326909015983164451653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH4)) = q11EdgeS001G017082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F01LogY ^ 2) 3 2 q11EdgeS001G017082F01LogH4 q11EdgeS001G017082F01LogH3 q11EdgeS001G017082F01LogH4_exact hBridge32
theorem q11EdgeS001G017082F01LogH2_exact : hsum (q11EdgeS001G017082F01LogY ^ 2) 2 4 = q11EdgeS001G017082F01LogH2 := by
  have hBridge1 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt2 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge6 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge8 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F01LogH2 = N3.frac (16541830615913429419852302569570163197209023034729647635084956163181248608) (82673365214260929423810655141116600048408695050990840450852944356980261665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F01LogH3 = N3.frac (8208833472599850258270025043782896897049905134495) (57434761139685652084055069115326909015983164451653) := rfl
  have hInt19 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57434761139685652084055069115326909015983164451653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16534673042852185884762131028223320009681739010198168090170588871396052333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174387093735905290249 : Int) * (8208833472599850258270025043782896897049905134495 : Int) * (16534673042852185884762131028223320009681739010198168090170588871396052333 : Int) = (1431514612248707018034308269368637505456804906295908982873458357039255 : Int) * 287886163618555309975561 * 57434761139685652084055069115326909015983164451653 := rfl
  have hBridge23 : ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH3) = N3.frac (1431514612248707018034308269368637505456804906295908982873458357039255) (16534673042852185884762131028223320009681739010198168090170588871396052333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16534673042852185884762131028223320009681739010198168090170588871396052333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82673365214260929423810655141116600048408695050990840450852944356980261665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16534673042852185884762131028223320009681739010198168090170588871396052333 + (1431514612248707018034308269368637505456804906295908982873458357039255 : Int) * 5) * (82673365214260929423810655141116600048408695050990840450852944356980261665 : Int) = (16541830615913429419852302569570163197209023034729647635084956163181248608 : Int) * 5 * 16534673042852185884762131028223320009681739010198168090170588871396052333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH3)) = N3.frac (16541830615913429419852302569570163197209023034729647635084956163181248608) (82673365214260929423810655141116600048408695050990840450852944356980261665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82673365214260929423810655141116600048408695050990840450852944356980261665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82673365214260929423810655141116600048408695050990840450852944356980261665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16541830615913429419852302569570163197209023034729647635084956163181248608 : Int) * 82673365214260929423810655141116600048408695050990840450852944356980261665 = (16541830615913429419852302569570163197209023034729647635084956163181248608 : Int) * 82673365214260929423810655141116600048408695050990840450852944356980261665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH3)) = q11EdgeS001G017082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F01LogY ^ 2) 2 3 q11EdgeS001G017082F01LogH3 q11EdgeS001G017082F01LogH2 q11EdgeS001G017082F01LogH3_exact hBridge32
theorem q11EdgeS001G017082F01LogH1_exact : hsum (q11EdgeS001G017082F01LogY ^ 2) 1 5 = q11EdgeS001G017082F01LogH1 := by
  have hBridge1 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt2 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge6 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge8 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F01LogH1 = N3.frac (7936390663422614396311702818001363769247986420757392008854854322486894772290939656686381312279747) (23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F01LogH2 = N3.frac (16541830615913429419852302569570163197209023034729647635084956163181248608) (82673365214260929423810655141116600048408695050990840450852944356980261665) := rfl
  have hInt19 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82673365214260929423810655141116600048408695050990840450852944356980261665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174387093735905290249 : Int) * (16541830615913429419852302569570163197209023034729647635084956163181248608 : Int) * (23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065 : Int) = (2884681766180763156842286249937155424667366703208945215091238463472302677898754708064467223392 : Int) * 287886163618555309975561 * 82673365214260929423810655141116600048408695050990840450852944356980261665 := rfl
  have hBridge23 : ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH2) = N3.frac (2884681766180763156842286249937155424667366703208945215091238463472302677898754708064467223392) (23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065 + (2884681766180763156842286249937155424667366703208945215091238463472302677898754708064467223392 : Int) * 3) * (23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065 : Int) = (7936390663422614396311702818001363769247986420757392008854854322486894772290939656686381312279747 : Int) * 3 * 23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH2)) = N3.frac (7936390663422614396311702818001363769247986420757392008854854322486894772290939656686381312279747) (23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7936390663422614396311702818001363769247986420757392008854854322486894772290939656686381312279747 : Int) * 23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065 = (7936390663422614396311702818001363769247986420757392008854854322486894772290939656686381312279747 : Int) * 23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH2)) = q11EdgeS001G017082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F01LogY ^ 2) 1 4 q11EdgeS001G017082F01LogH2 q11EdgeS001G017082F01LogH1 q11EdgeS001G017082F01LogH2_exact hBridge32
theorem q11EdgeS001G017082F01LogH0_exact : hsum (q11EdgeS001G017082F01LogY ^ 2) 0 6 = q11EdgeS001G017082F01LogH0 := by
  have hBridge1 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt2 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge6 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge8 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F01LogH0 = N3.frac (6853223807414340986798423370644041326354936337724831560513112135067814278190002253385694698218096253588701835080072507468) (6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F01LogH1 = N3.frac (7936390663422614396311702818001363769247986420757392008854854322486894772290939656686381312279747) (23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065) := rfl
  have hInt19 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174387093735905290249 : Int) * (7936390663422614396311702818001363769247986420757392008854854322486894772290939656686381312279747 : Int) * (6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465 : Int) = (1384004102547043029728220491379335475111403974705628558111907508925578858239044461869440760464726135284187723919287003 : Int) * 287886163618555309975561 * 23800517944969300899464581595254279841469957162162549190919289252070267408839122705934950535169065 := rfl
  have hBridge23 : ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH1) = N3.frac (1384004102547043029728220491379335475111403974705628558111907508925578858239044461869440760464726135284187723919287003) (6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465 + (1384004102547043029728220491379335475111403974705628558111907508925578858239044461869440760464726135284187723919287003 : Int) * 1) * (6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465 : Int) = (6853223807414340986798423370644041326354936337724831560513112135067814278190002253385694698218096253588701835080072507468 : Int) * 1 * 6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH1)) = N3.frac (6853223807414340986798423370644041326354936337724831560513112135067814278190002253385694698218096253588701835080072507468) (6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6853223807414340986798423370644041326354936337724831560513112135067814278190002253385694698218096253588701835080072507468 : Int) * 6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465 = (6853223807414340986798423370644041326354936337724831560513112135067814278190002253385694698218096253588701835080072507468 : Int) * 6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082F01LogY ^ 2) * q11EdgeS001G017082F01LogH1)) = q11EdgeS001G017082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F01LogY ^ 2) 0 5 q11EdgeS001G017082F01LogH1 q11EdgeS001G017082F01LogH0 q11EdgeS001G017082F01LogH1_exact hBridge32
theorem q11EdgeS001G017082F01LogP0_exact : (q11EdgeS001G017082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082F01LogP0 := by
  have hBridge1 : q11EdgeS001G017082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082F01LogP1_exact : (q11EdgeS001G017082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082F01LogP1 := by
  have hBridge1 : q11EdgeS001G017082F01LogP1 = N3.frac (174387093735905290249) (287886163618555309975561) := rfl
  have hBridge2 : q11EdgeS001G017082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt4 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge8 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge10 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (174387093735905290249 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 1 * 287886163618555309975561 := rfl
  have hBridge15 : (q11EdgeS001G017082F01LogP0 * (q11EdgeS001G017082F01LogY ^ 2)) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174387093735905290249 : Int) * 287886163618555309975561 = (174387093735905290249 : Int) * 287886163618555309975561 := rfl
  have hBridge19 : (q11EdgeS001G017082F01LogP0 * (q11EdgeS001G017082F01LogY ^ 2)) = q11EdgeS001G017082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F01LogY ^ 2) 0 q11EdgeS001G017082F01LogP0 q11EdgeS001G017082F01LogP1 q11EdgeS001G017082F01LogP0_exact hBridge19
theorem q11EdgeS001G017082F01LogP2_exact : (q11EdgeS001G017082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082F01LogP2 := by
  have hBridge1 : q11EdgeS001G017082F01LogP2 = N3.frac (30410858461655418121245308530464934482001) (82878443203009598966890431623848353558417264721) := rfl
  have hBridge2 : q11EdgeS001G017082F01LogP1 = N3.frac (174387093735905290249) (287886163618555309975561) := rfl
  have hBridge3 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt4 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge8 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge10 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge9.trans hBridge8
  have hInt11 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82878443203009598966890431623848353558417264721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174387093735905290249 : Int) * (174387093735905290249 : Int) * (82878443203009598966890431623848353558417264721 : Int) = (30410858461655418121245308530464934482001 : Int) * 287886163618555309975561 * 287886163618555309975561 := rfl
  have hBridge15 : (q11EdgeS001G017082F01LogP1 * (q11EdgeS001G017082F01LogY ^ 2)) = N3.frac (30410858461655418121245308530464934482001) (82878443203009598966890431623848353558417264721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82878443203009598966890431623848353558417264721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82878443203009598966890431623848353558417264721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30410858461655418121245308530464934482001 : Int) * 82878443203009598966890431623848353558417264721 = (30410858461655418121245308530464934482001 : Int) * 82878443203009598966890431623848353558417264721 := rfl
  have hBridge19 : (q11EdgeS001G017082F01LogP1 * (q11EdgeS001G017082F01LogY ^ 2)) = q11EdgeS001G017082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F01LogY ^ 2) 1 q11EdgeS001G017082F01LogP1 q11EdgeS001G017082F01LogP2 q11EdgeS001G017082F01LogP1_exact hBridge19
theorem q11EdgeS001G017082F01LogP3_exact : (q11EdgeS001G017082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082F01LogP3 := by
  have hBridge1 : q11EdgeS001G017082F01LogP3 = N3.frac (5303261225142051956809279004054364910192968481986714371308249) (23859557060392764624476379550105800879771629163345119899236058977483481) := rfl
  have hBridge2 : q11EdgeS001G017082F01LogP2 = N3.frac (30410858461655418121245308530464934482001) (82878443203009598966890431623848353558417264721) := rfl
  have hBridge3 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt4 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge8 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge10 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge9.trans hBridge8
  have hInt11 : (82878443203009598966890431623848353558417264721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23859557060392764624476379550105800879771629163345119899236058977483481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30410858461655418121245308530464934482001 : Int) * (174387093735905290249 : Int) * (23859557060392764624476379550105800879771629163345119899236058977483481 : Int) = (5303261225142051956809279004054364910192968481986714371308249 : Int) * 82878443203009598966890431623848353558417264721 * 287886163618555309975561 := rfl
  have hBridge15 : (q11EdgeS001G017082F01LogP2 * (q11EdgeS001G017082F01LogY ^ 2)) = N3.frac (5303261225142051956809279004054364910192968481986714371308249) (23859557060392764624476379550105800879771629163345119899236058977483481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23859557060392764624476379550105800879771629163345119899236058977483481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23859557060392764624476379550105800879771629163345119899236058977483481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5303261225142051956809279004054364910192968481986714371308249 : Int) * 23859557060392764624476379550105800879771629163345119899236058977483481 = (5303261225142051956809279004054364910192968481986714371308249 : Int) * 23859557060392764624476379550105800879771629163345119899236058977483481 := rfl
  have hBridge19 : (q11EdgeS001G017082F01LogP2 * (q11EdgeS001G017082F01LogY ^ 2)) = q11EdgeS001G017082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F01LogY ^ 2) 2 q11EdgeS001G017082F01LogP2 q11EdgeS001G017082F01LogP3 q11EdgeS001G017082F01LogP2_exact hBridge19
theorem q11EdgeS001G017082F01LogP4_exact : (q11EdgeS001G017082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082F01LogP4 := by
  have hBridge1 : q11EdgeS001G017082F01LogP4 = N3.frac (924820312374838943957360802474146788064806899625203273169110117609613538192964001) (6868836347754487994073472321862707024955254592254703951203258081405560579751550564483391207841) := rfl
  have hBridge2 : q11EdgeS001G017082F01LogP3 = N3.frac (5303261225142051956809279004054364910192968481986714371308249) (23859557060392764624476379550105800879771629163345119899236058977483481) := rfl
  have hBridge3 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt4 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge8 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge10 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge9.trans hBridge8
  have hInt11 : (23859557060392764624476379550105800879771629163345119899236058977483481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6868836347754487994073472321862707024955254592254703951203258081405560579751550564483391207841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5303261225142051956809279004054364910192968481986714371308249 : Int) * (174387093735905290249 : Int) * (6868836347754487994073472321862707024955254592254703951203258081405560579751550564483391207841 : Int) = (924820312374838943957360802474146788064806899625203273169110117609613538192964001 : Int) * 23859557060392764624476379550105800879771629163345119899236058977483481 * 287886163618555309975561 := rfl
  have hBridge15 : (q11EdgeS001G017082F01LogP3 * (q11EdgeS001G017082F01LogY ^ 2)) = N3.frac (924820312374838943957360802474146788064806899625203273169110117609613538192964001) (6868836347754487994073472321862707024955254592254703951203258081405560579751550564483391207841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6868836347754487994073472321862707024955254592254703951203258081405560579751550564483391207841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6868836347754487994073472321862707024955254592254703951203258081405560579751550564483391207841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (924820312374838943957360802474146788064806899625203273169110117609613538192964001 : Int) * 6868836347754487994073472321862707024955254592254703951203258081405560579751550564483391207841 = (924820312374838943957360802474146788064806899625203273169110117609613538192964001 : Int) * 6868836347754487994073472321862707024955254592254703951203258081405560579751550564483391207841 := rfl
  have hBridge19 : (q11EdgeS001G017082F01LogP3 * (q11EdgeS001G017082F01LogY ^ 2)) = q11EdgeS001G017082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F01LogY ^ 2) 3 q11EdgeS001G017082F01LogP3 q11EdgeS001G017082F01LogP4 q11EdgeS001G017082F01LogP3_exact hBridge19
theorem q11EdgeS001G017082F01LogP5_exact : (q11EdgeS001G017082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082F01LogP5 := by
  have hBridge1 : q11EdgeS001G017082F01LogP5 = N3.frac (161276726502980250186290765833183912050661320221444798832869034863967428939460642084652113125513326249) (1977442944678728410900056320390378640946558422438708782670995736669231947859094721190137159439431898254954587981573801) := rfl
  have hBridge2 : q11EdgeS001G017082F01LogP4 = N3.frac (924820312374838943957360802474146788064806899625203273169110117609613538192964001) (6868836347754487994073472321862707024955254592254703951203258081405560579751550564483391207841) := rfl
  have hBridge3 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt4 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge8 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge10 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge9.trans hBridge8
  have hInt11 : (6868836347754487994073472321862707024955254592254703951203258081405560579751550564483391207841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1977442944678728410900056320390378640946558422438708782670995736669231947859094721190137159439431898254954587981573801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (924820312374838943957360802474146788064806899625203273169110117609613538192964001 : Int) * (174387093735905290249 : Int) * (1977442944678728410900056320390378640946558422438708782670995736669231947859094721190137159439431898254954587981573801 : Int) = (161276726502980250186290765833183912050661320221444798832869034863967428939460642084652113125513326249 : Int) * 6868836347754487994073472321862707024955254592254703951203258081405560579751550564483391207841 * 287886163618555309975561 := rfl
  have hBridge15 : (q11EdgeS001G017082F01LogP4 * (q11EdgeS001G017082F01LogY ^ 2)) = N3.frac (161276726502980250186290765833183912050661320221444798832869034863967428939460642084652113125513326249) (1977442944678728410900056320390378640946558422438708782670995736669231947859094721190137159439431898254954587981573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1977442944678728410900056320390378640946558422438708782670995736669231947859094721190137159439431898254954587981573801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1977442944678728410900056320390378640946558422438708782670995736669231947859094721190137159439431898254954587981573801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161276726502980250186290765833183912050661320221444798832869034863967428939460642084652113125513326249 : Int) * 1977442944678728410900056320390378640946558422438708782670995736669231947859094721190137159439431898254954587981573801 = (161276726502980250186290765833183912050661320221444798832869034863967428939460642084652113125513326249 : Int) * 1977442944678728410900056320390378640946558422438708782670995736669231947859094721190137159439431898254954587981573801 := rfl
  have hBridge19 : (q11EdgeS001G017082F01LogP4 * (q11EdgeS001G017082F01LogY ^ 2)) = q11EdgeS001G017082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F01LogY ^ 2) 4 q11EdgeS001G017082F01LogP4 q11EdgeS001G017082F01LogP5 q11EdgeS001G017082F01LogP4_exact hBridge19
theorem q11EdgeS001G017082F01LogP6_exact : (q11EdgeS001G017082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082F01LogP6 := by
  have hBridge1 : q11EdgeS001G017082F01LogP6 = N3.frac (28124579622095177893984226883249607708060195474399082378393691478876833922409065386432007987083230835145771077387775446001) (569278463118138223537841565046173041701802897145269648936147379797864377590589514098410192286137723796836734082702814314627384589751627877361) := rfl
  have hBridge2 : q11EdgeS001G017082F01LogP5 = N3.frac (161276726502980250186290765833183912050661320221444798832869034863967428939460642084652113125513326249) (1977442944678728410900056320390378640946558422438708782670995736669231947859094721190137159439431898254954587981573801) := rfl
  have hBridge3 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hInt4 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge8 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge10 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge9.trans hBridge8
  have hInt11 : (1977442944678728410900056320390378640946558422438708782670995736669231947859094721190137159439431898254954587981573801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (569278463118138223537841565046173041701802897145269648936147379797864377590589514098410192286137723796836734082702814314627384589751627877361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161276726502980250186290765833183912050661320221444798832869034863967428939460642084652113125513326249 : Int) * (174387093735905290249 : Int) * (569278463118138223537841565046173041701802897145269648936147379797864377590589514098410192286137723796836734082702814314627384589751627877361 : Int) = (28124579622095177893984226883249607708060195474399082378393691478876833922409065386432007987083230835145771077387775446001 : Int) * 1977442944678728410900056320390378640946558422438708782670995736669231947859094721190137159439431898254954587981573801 * 287886163618555309975561 := rfl
  have hBridge15 : (q11EdgeS001G017082F01LogP5 * (q11EdgeS001G017082F01LogY ^ 2)) = N3.frac (28124579622095177893984226883249607708060195474399082378393691478876833922409065386432007987083230835145771077387775446001) (569278463118138223537841565046173041701802897145269648936147379797864377590589514098410192286137723796836734082702814314627384589751627877361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (569278463118138223537841565046173041701802897145269648936147379797864377590589514098410192286137723796836734082702814314627384589751627877361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (569278463118138223537841565046173041701802897145269648936147379797864377590589514098410192286137723796836734082702814314627384589751627877361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28124579622095177893984226883249607708060195474399082378393691478876833922409065386432007987083230835145771077387775446001 : Int) * 569278463118138223537841565046173041701802897145269648936147379797864377590589514098410192286137723796836734082702814314627384589751627877361 = (28124579622095177893984226883249607708060195474399082378393691478876833922409065386432007987083230835145771077387775446001 : Int) * 569278463118138223537841565046173041701802897145269648936147379797864377590589514098410192286137723796836734082702814314627384589751627877361 := rfl
  have hBridge19 : (q11EdgeS001G017082F01LogP5 * (q11EdgeS001G017082F01LogY ^ 2)) = q11EdgeS001G017082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F01LogY ^ 2) 5 q11EdgeS001G017082F01LogP5 q11EdgeS001G017082F01LogP6 q11EdgeS001G017082F01LogP5_exact hBridge19
def q11EdgeS001G017082F01LogPositive : QI := ⟨((2994360263121 : Rat) / 1099511627776), ((748590065781 : Rat) / 274877906944)⟩
theorem q11EdgeS001G017082F01LogPositive_exact : logPos q11EdgeS001G017082F01LogArgument q11EdgeS001G017082F01LogK = q11EdgeS001G017082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082F01LogArgument q11EdgeS001G017082F01LogK q11EdgeS001G017082F01LogDown q11EdgeS001G017082F01LogUp q11EdgeS001G017082F01LogY q11EdgeS001G017082F01LogH0 q11EdgeS001G017082F01LogP6 q11EdgeS001G017082F01LogPositive
    q11EdgeS001G017082F01LogDown_exact q11EdgeS001G017082F01LogUp_exact q11EdgeS001G017082F01LogY_exact q11EdgeS001G017082F01LogH0_exact q11EdgeS001G017082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F01LogDown = N3.frac (261672336387) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G017082F01LogUp = N3.frac (1046689345549) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082F01LogY = N3.frac (-13205570557) (536550243331) := rfl
  have hBridge7 : q11EdgeS001G017082F01LogH0 = N3.frac (6853223807414340986798423370644041326354936337724831560513112135067814278190002253385694698218096253588701835080072507468) (6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465) := rfl
  have hBridge8 : q11EdgeS001G017082F01LogP6 = N3.frac (28124579622095177893984226883249607708060195474399082378393691478876833922409065386432007987083230835145771077387775446001) (569278463118138223537841565046173041701802897145269648936147379797864377590589514098410192286137723796836734082702814314627384589751627877361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (261672336387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261672336386 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (536550243331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536550243330 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13205570557 : Int) * 1 < (0 : Int) * 536550243331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13205570556 rfl
  have hBridge16 : q11EdgeS001G017082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G017082F01LogY) = N3.frac (13205570557) (536550243331) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13205570557) (536550243331))
  have hInt18 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13205570557 : Int) * (6853223807414340986798423370644041326354936337724831560513112135067814278190002253385694698218096253588701835080072507468 : Int) * (3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915 : Int) = (-90500730531722259634823585357397650266803975433068444023296317423290935430410101009073783471779892250982966541185275242044583419676 : Int) * 536550243331 * 6851839803311793943768695150152661990879824933750125931955000227558888699331763208923825257457631527453417647356153220465 := rfl
  have hBridge22 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogH0) = N3.frac (-90500730531722259634823585357397650266803975433068444023296317423290935430410101009073783471779892250982966541185275242044583419676) (3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-90500730531722259634823585357397650266803975433068444023296317423290935430410101009073783471779892250982966541185275242044583419676 : Int) * (3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915 : Int) = (-181001461063444519269647170714795300533607950866136888046592634846581870860820202018147566943559784501965933082370550484089166839352 : Int) * 1 * 3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogH0)) = N3.frac (-181001461063444519269647170714795300533607950866136888046592634846581870860820202018147566943559784501965933082370550484089166839352) (3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (569278463118138223537841565046173041701802897145269648936147379797864377590589514098410192286137723796836734082702814314627384589751627877361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305446497909134772838920963412050009775434754804695195392298821912222205390367667285239043751377694881371218880153536098671833194227355546451407576129491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13205570557 : Int) * (28124579622095177893984226883249607708060195474399082378393691478876833922409065386432007987083230835145771077387775446001 : Int) * (305446497909134772838920963412050009775434754804695195392298821912222205390367667285239043751377694881371218880153536098671833194227355546451407576129491 : Int) = (371401120585542267848475373951848896031359968940389169523933265147997705475143976376954351956615149425035515342614175901438348992557 : Int) * 536550243331 * 569278463118138223537841565046173041701802897145269648936147379797864377590589514098410192286137723796836734082702814314627384589751627877361 := rfl
  have hBridge32 : ((-q11EdgeS001G017082F01LogY) * q11EdgeS001G017082F01LogP6) = N3.frac (371401120585542267848475373951848896031359968940389169523933265147997705475143976376954351956615149425035515342614175901438348992557) (305446497909134772838920963412050009775434754804695195392298821912222205390367667285239043751377694881371218880153536098671833194227355546451407576129491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (536550243331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13205570557 : Int) * (-13205570557 : Int) * (287886163618555309975561 : Int) = (174387093735905290249 : Int) * 536550243331 * 536550243331 := rfl
  have hBridge37 : (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) = N3.frac (174387093735905290249) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G017082F01LogY ^ 2) = (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogY) := pow_two q11EdgeS001G017082F01LogY
  have hBridge39 : (q11EdgeS001G017082F01LogY ^ 2) = N3.frac (174387093735905290249) (287886163618555309975561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 287886163618555309975561 - (174387093735905290249 : Int) * 1) * (287886163618555309975561 : Int) = (287711776524819404685312 : Int) * 1 * 287886163618555309975561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G017082F01LogY ^ 2)) = N3.frac (287711776524819404685312) (287886163618555309975561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (305446497909134772838920963412050009775434754804695195392298821912222205390367667285239043751377694881371218880153536098671833194227355546451407576129491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (287886163618555309975561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (305261473639844912802694192296784616392834459615206876947927619505342716992974182526862368629835950380243409432364522667442654053629041613897073134927872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (287711776524819404685312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (371401120585542267848475373951848896031359968940389169523933265147997705475143976376954351956615149425035515342614175901438348992557 : Int) * 287886163618555309975561 * (305261473639844912802694192296784616392834459615206876947927619505342716992974182526862368629835950380243409432364522667442654053629041613897073134927872 : Int) = (371401120585542267848475373951848896031359968940389169523933265147997705475143976376954351956615149425035515342614175901438348992557 : Int) * 305446497909134772838920963412050009775434754804695195392298821912222205390367667285239043751377694881371218880153536098671833194227355546451407576129491 * (287711776524819404685312 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G017082F01LogY) * q11EdgeS001G017082F01LogP6) / ((1 : Rat) - (q11EdgeS001G017082F01LogY ^ 2))) = N3.frac (371401120585542267848475373951848896031359968940389169523933265147997705475143976376954351956615149425035515342614175901438348992557) (305261473639844912802694192296784616392834459615206876947927619505342716992974182526862368629835950380243409432364522667442654053629041613897073134927872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (305261473639844912802694192296784616392834459615206876947927619505342716992974182526862368629835950380243409432364522667442654053629041613897073134927872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (152630736819922456401347096148392308196417229807603438473963809752671358496487091263431184314917975190121704716182261333721327026814520806948536567463936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (371401120585542267848475373951848896031359968940389169523933265147997705475143976376954351956615149425035515342614175901438348992557 : Int) * (152630736819922456401347096148392308196417229807603438473963809752671358496487091263431184314917975190121704716182261333721327026814520806948536567463936 : Int) = (371401120585542267848475373951848896031359968940389169523933265147997705475143976376954351956615149425035515342614175901438348992557 : Int) * 1 * 305261473639844912802694192296784616392834459615206876947927619505342716992974182526862368629835950380243409432364522667442654053629041613897073134927872 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G017082F01LogY) * q11EdgeS001G017082F01LogP6) / ((1 : Rat) - (q11EdgeS001G017082F01LogY ^ 2)))) = N3.frac (371401120585542267848475373951848896031359968940389169523933265147997705475143976376954351956615149425035515342614175901438348992557) (152630736819922456401347096148392308196417229807603438473963809752671358496487091263431184314917975190121704716182261333721327026814520806948536567463936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G017082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G017082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G017082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G017082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1046689345549 : Int) * 274877906944 - (261672336387 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G017082F01LogUp - q11EdgeS001G017082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046689345548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (261672336387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1046689345548 : Int) = (1 : Int) * 1099511627776 * (261672336387 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G017082F01LogUp - q11EdgeS001G017082F01LogDown) / q11EdgeS001G017082F01LogDown) = N3.frac (1) (1046689345548) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (152630736819922456401347096148392308196417229807603438473963809752671358496487091263431184314917975190121704716182261333721327026814520806948536567463936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (763153684099612282006735480741961540982086149038017192369819048763356792482435456317155921574589875950608523580911306668606635134072604034742682837319680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-181001461063444519269647170714795300533607950866136888046592634846581870860820202018147566943559784501965933082370550484089166839352 : Int) * 152630736819922456401347096148392308196417229807603438473963809752671358496487091263431184314917975190121704716182261333721327026814520806948536567463936 - (371401120585542267848475373951848896031359968940389169523933265147997705475143976376954351956615149425035515342614175901438348992557 : Int) * 3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915) * (763153684099612282006735480741961540982086149038017192369819048763356792482435456317155921574589875950608523580911306668606635134072604034742682837319680 : Int) = (-37573053330556674142567714444344002253761609695418541782836103676758967107885503132147897021679251565916364282539948932608458008507721186858847943532769 : Int) * 3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915 * 152630736819922456401347096148392308196417229807603438473963809752671358496487091263431184314917975190121704716182261333721327026814520806948536567463936 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082F01LogY) * q11EdgeS001G017082F01LogP6) / ((1 : Rat) - (q11EdgeS001G017082F01LogY ^ 2))))) = N3.frac (-37573053330556674142567714444344002253761609695418541782836103676758967107885503132147897021679251565916364282539948932608458008507721186858847943532769) (763153684099612282006735480741961540982086149038017192369819048763356792482435456317155921574589875950608523580911306668606635134072604034742682837319680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G017082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (763153684099612282006735480741961540982086149038017192369819048763356792482435456317155921574589875950608523580911306668606635134072604034742682837319680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (72780006799660900307344005655475763414581885246087760197622208477340392349475427276340095670184123606739857061473017374859488976866970447038906368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37573053330556674142567714444344002253761609695418541782836103676758967107885503132147897021679251565916364282539948932608458008507721186858847943532769 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 763153684099612282006735480741961540982086149038017192369819048763356792482435456317155921574589875950608523580911306668606635134072604034742682837319680) * (72780006799660900307344005655475763414581885246087760197622208477340392349475427276340095670184123606739857061473017374859488976866970447038906368000000000000000000000 : Int) = (198205780462242984621647790210397304412413384284833926778484755904807069785374599713653114139385139111233726603498963760474659583179906805279277112585547202996087529199 : Int) * 763153684099612282006735480741961540982086149038017192369819048763356792482435456317155921574589875950608523580911306668606635134072604034742682837319680 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082F01LogY) * q11EdgeS001G017082F01LogP6) / ((1 : Rat) - (q11EdgeS001G017082F01LogY ^ 2))))) + ((q11EdgeS001G017082F01LogK : Rat) * L2.lo)) = N3.frac (198205780462242984621647790210397304412413384284833926778484755904807069785374599713653114139385139111233726603498963760474659583179906805279277112585547202996087529199) (72780006799660900307344005655475763414581885246087760197622208477340392349475427276340095670184123606739857061473017374859488976866970447038906368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (152630736819922456401347096148392308196417229807603438473963809752671358496487091263431184314917975190121704716182261333721327026814520806948536567463936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (254384561366537427335578493580653846994028716346005730789939682921118930827478485439051973858196625316869507860303768889535545044690868011580894279106560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-181001461063444519269647170714795300533607950866136888046592634846581870860820202018147566943559784501965933082370550484089166839352 : Int) * 152630736819922456401347096148392308196417229807603438473963809752671358496487091263431184314917975190121704716182261333721327026814520806948536567463936 + (371401120585542267848475373951848896031359968940389169523933265147997705475143976376954351956615149425035515342614175901438348992557 : Int) * 3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915) * (254384561366537427335578493580653846994028716346005730789939682921118930827478485439051973858196625316869507860303768889535545044690868011580894279106560 : Int) = (-12524351110185558046284567746162859858425618651966684274174167995785025137548723493555973322309270600715606920991265812786034285027193142614821484535733 : Int) * 3676356313731974220191225513994770373003964970982311023142348520638882103758403646845351832532215918478068445456513559260615038968915 * 152630736819922456401347096148392308196417229807603438473963809752671358496487091263431184314917975190121704716182261333721327026814520806948536567463936 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F01LogY) * q11EdgeS001G017082F01LogP6) / ((1 : Rat) - (q11EdgeS001G017082F01LogY ^ 2))))) = N3.frac (-12524351110185558046284567746162859858425618651966684274174167995785025137548723493555973322309270600715606920991265812786034285027193142614821484535733) (254384561366537427335578493580653846994028716346005730789939682921118930827478485439051973858196625316869507860303768889535545044690868011580894279106560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (254384561366537427335578493580653846994028716346005730789939682921118930827478485439051973858196625316869507860303768889535545044690868011580894279106560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046689345548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (69377607645419298364248680067451049180189649912547017488165368069396072043857768756105083779508170540964411234628300606236966830370236730431152985210880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12524351110185558046284567746162859858425618651966684274174167995785025137548723493555973322309270600715606920991265812786034285027193142614821484535733 : Int) * 1046689345548 + (1 : Int) * 254384561366537427335578493580653846994028716346005730789939682921118930827478485439051973858196625316869507860303768889535545044690868011580894279106560) * (69377607645419298364248680067451049180189649912547017488165368069396072043857768756105083779508170540964411234628300606236966830370236730431152985210880 : Int) = (-3415732120893414746671404185326645719441988016173700718810145557968302939446792705487383421478840371087089286262636315184918816961954316992425776047549 : Int) * 254384561366537427335578493580653846994028716346005730789939682921118930827478485439051973858196625316869507860303768889535545044690868011580894279106560 * 1046689345548 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F01LogY) * q11EdgeS001G017082F01LogP6) / ((1 : Rat) - (q11EdgeS001G017082F01LogY ^ 2))))) + ((q11EdgeS001G017082F01LogUp - q11EdgeS001G017082F01LogDown) / q11EdgeS001G017082F01LogDown)) = N3.frac (-3415732120893414746671404185326645719441988016173700718810145557968302939446792705487383421478840371087089286262636315184918816961954316992425776047549) (69377607645419298364248680067451049180189649912547017488165368069396072043857768756105083779508170540964411234628300606236966830370236730431152985210880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G017082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (69377607645419298364248680067451049180189649912547017488165368069396072043857768756105083779508170540964411234628300606236966830370236730431152985210880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6616364254514627300667636877770523946780171386007978199783837134303672031770493388758190515471283964249077914679365215896317179715179131548991488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3415732120893414746671404185326645719441988016173700718810145557968302939446792705487383421478840371087089286262636315184918816961954316992425776047549 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 69377607645419298364248680067451049180189649912547017488165368069396072043857768756105083779508170540964411234628300606236966830370236730431152985210880) * (6616364254514627300667636877770523946780171386007978199783837134303672031770493388758190515471283964249077914679365215896317179715179131548991488000000000000000000000 : Int) = (18018707314755683468545778585076115237005705849378896852810748370878475220560070577623847481758298575628776263235738955501309755387517829454091017667692772738952857811 : Int) * 69377607645419298364248680067451049180189649912547017488165368069396072043857768756105083779508170540964411234628300606236966830370236730431152985210880 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F01LogY) * q11EdgeS001G017082F01LogP6) / ((1 : Rat) - (q11EdgeS001G017082F01LogY ^ 2))))) + ((q11EdgeS001G017082F01LogUp - q11EdgeS001G017082F01LogDown) / q11EdgeS001G017082F01LogDown)) + ((q11EdgeS001G017082F01LogK : Rat) * L2.hi)) = N3.frac (18018707314755683468545778585076115237005705849378896852810748370878475220560070577623847481758298575628776263235738955501309755387517829454091017667692772738952857811) (6616364254514627300667636877770523946780171386007978199783837134303672031770493388758190515471283964249077914679365215896317179715179131548991488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (72780006799660900307344005655475763414581885246087760197622208477340392349475427276340095670184123606739857061473017374859488976866970447038906368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2994360263121 : Int) * 72780006799660900307344005655475763414581885246087760197622208477340392349475427276340095670184123606739857061473017374859488976866970447038906368000000000000000000000 ≤ (198205780462242984621647790210397304412413384284833926778484755904807069785374599713653114139385139111233726603498963760474659583179906805279277112585547202996087529199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72499151510150758394778681649468061951195000832182604934355001093437283577529769952030458382450745813427202982663025526636291719047180930953766689912103388966419431424 rfl
  have hInt115 : (198205780462242984621647790210397304412413384284833926778484755904807069785374599713653114139385139111233726603498963760474659583179906805279277112585547202996087529199 : Int) * 1099511627776 < ((2994360263121 : Int)+1) * 72780006799660900307344005655475763414581885246087760197622208477340392349475427276340095670184123606739857061473017374859488976866970447038906368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280855289510141912565324006007701463386884413905155263267207383903108771945657324309637287733377793312654078809991848223197257819789516085139678087896611033580568575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082F01LogY) * q11EdgeS001G017082F01LogP6) / ((1 : Rat) - (q11EdgeS001G017082F01LogY ^ 2))))) + ((q11EdgeS001G017082F01LogK : Rat) * L2.lo))) = N3.frac (2994360263121) 1099511627776 := root129_rdn_cert (2994360263121 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6616364254514627300667636877770523946780171386007978199783837134303672031770493388758190515471283964249077914679365215896317179715179131548991488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2994360263124 : Int)-1) * 6616364254514627300667636877770523946780171386007978199783837134303672031770493388758190515471283964249077914679365215896317179715179131548991488000000000000000000000 < (18018707314755683468545778585076115237005705849378896852810748370878475220560070577623847481758298575628776263235738955501309755387517829454091017667692772738952857811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308369568758312758757290204453230604550354335170998937210770401493224083133824776068479946298562187805831731549106707509051793173189725297958576476894613499686158335 rfl
  have hInt119 : (18018707314755683468545778585076115237005705849378896852810748370878475220560070577623847481758298575628776263235738955501309755387517829454091017667692772738952857811 : Int) * 1099511627776 ≤ (2994360263124 : Int) * 6616364254514627300667636877770523946780171386007978199783837134303672031770493388758190515471283964249077914679365215896317179715179131548991488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6307994685756314541910346673317293342229817050836979262573066732810447948636668612689710569172721776443246183130258508387265386541989406251032911523105386500313841664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F01LogY) * q11EdgeS001G017082F01LogP6) / ((1 : Rat) - (q11EdgeS001G017082F01LogY ^ 2))))) + ((q11EdgeS001G017082F01LogUp - q11EdgeS001G017082F01LogDown) / q11EdgeS001G017082F01LogDown)) + ((q11EdgeS001G017082F01LogK : Rat) * L2.hi))) = N3.frac (2994360263124) 1099511627776 := root129_rup_cert (2994360263124 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G017082F01LogPositive.lo = N3.frac (2994360263121) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G017082F01LogPositive.hi = N3.frac (748590065781) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2994360263121 : Int) * 1099511627776 = (2994360263121 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082F01LogY) * q11EdgeS001G017082F01LogP6) / ((1 : Rat) - (q11EdgeS001G017082F01LogY ^ 2))))) + ((q11EdgeS001G017082F01LogK : Rat) * L2.lo))) = q11EdgeS001G017082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2994360263124 : Int) * 274877906944 = (748590065781 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G017082F01LogY * q11EdgeS001G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F01LogY) * q11EdgeS001G017082F01LogP6) / ((1 : Rat) - (q11EdgeS001G017082F01LogY ^ 2))))) + ((q11EdgeS001G017082F01LogUp - q11EdgeS001G017082F01LogDown) / q11EdgeS001G017082F01LogDown)) + ((q11EdgeS001G017082F01LogK : Rat) * L2.hi))) = q11EdgeS001G017082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G017082F01LogValue : QI := ⟨((2994360263121 : Rat) / 1099511627776), ((748590065781 : Rat) / 274877906944)⟩
theorem q11EdgeS001G017082F01LogValue_exact : logI q11EdgeS001G017082F01LogArgument = q11EdgeS001G017082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082F01LogArgument q11EdgeS001G017082F01LogK q11EdgeS001G017082F01LogPositive q11EdgeS001G017082F01LogValue q11EdgeS001G017082F01LogK_exact q11EdgeS001G017082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F01LogArgument = N3.frac (23891747878801794826126824008137563765528521) (1568591884041326121709456102087488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt7 : (0 : Int) * 1568591884041326121709456102087488025000000 < (23891747878801794826126824008137563765528521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23891747878801794826126824008137563765528520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082F01LogPositive.lo = N3.frac (2994360263121) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G017082F01LogPositive.hi = N3.frac (748590065781) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G017082F01LogValue.lo = N3.frac (2994360263121) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G017082F01LogValue.hi = N3.frac (748590065781) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2994360263121 : Int) * 1099511627776 = (2994360263121 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G017082F01LogPositive.lo = q11EdgeS001G017082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748590065781 : Int) * 274877906944 = (748590065781 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G017082F01LogPositive.hi = q11EdgeS001G017082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082F01AtanMagnitude : Rat := ((4886285930346234877789 : Rat) / 126323733725000000000)
def q11EdgeS001G017082F01AtanReduced : Rat := ((126323733725000000000 : Rat) / 4886285930346234877789)
def q11EdgeS001G017082F01AtanRatio : Rat := ((126323733725000000000 : Rat) / 4886285930346234877789)
def q11EdgeS001G017082F01AtanDown : Rat := ((28425355387 : Rat) / 1099511627776)
def q11EdgeS001G017082F01AtanUp : Rat := ((7106338847 : Rat) / 274877906944)
def q11EdgeS001G017082F01AtanIndex : Nat := 0
theorem q11EdgeS001G017082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082F01AtanArgument = q11EdgeS001G017082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082F01AtanArgument = N3.frac (4886285930346234877789) (126323733725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (0 : Int) * 126323733725000000000 ≤ (4886285930346234877789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886285930346234877789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082F01AtanMagnitude = N3.frac (4886285930346234877789) (126323733725000000000) := rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4886285930346234877789 : Int) * 126323733725000000000 = (4886285930346234877789 : Int) * 126323733725000000000 := rfl
  have hBridge11 : q11EdgeS001G017082F01AtanArgument = q11EdgeS001G017082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082F01AtanMagnitude = q11EdgeS001G017082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G017082F01AtanMagnitude = N3.frac (4886285930346234877789) (126323733725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (1 : Int) * 126323733725000000000 < (4886285930346234877789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4759962196621234877788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4886285930346234877789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4886285930346234877789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 126323733725000000000 * (4886285930346234877789 : Int) = (126323733725000000000 : Int) * 1 * (4886285930346234877789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082F01AtanMagnitude) = N3.frac (126323733725000000000) (4886285930346234877789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082F01AtanReduced = N3.frac (126323733725000000000) (4886285930346234877789) := rfl
  have hInt14 : (4886285930346234877789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4886285930346234877789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (126323733725000000000 : Int) * 4886285930346234877789 = (126323733725000000000 : Int) * 4886285930346234877789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082F01AtanMagnitude) = q11EdgeS001G017082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082F01AtanIndex_exact : atIdx q11EdgeS001G017082F01AtanReduced = q11EdgeS001G017082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G017082F01AtanReduced = N3.frac (126323733725000000000) (4886285930346234877789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4886285930346234877789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4886285930346234877788 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (126323733725000000000 : Int) * 8 < (1 : Int) * 4886285930346234877789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3875696060546234877788 rfl
  have hBridge13 : q11EdgeS001G017082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082F01AtanIndex]
theorem q11EdgeS001G017082F01AtanRatio_exact : (q11EdgeS001G017082F01AtanReduced - (q11EdgeS001G017082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082F01AtanReduced * ((q11EdgeS001G017082F01AtanIndex : Rat) / 4)) = q11EdgeS001G017082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G017082F01AtanReduced = N3.frac (126323733725000000000) (4886285930346234877789) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4886285930346234877789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4886285930346234877789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((126323733725000000000 : Int) * 1 - (0 : Int) * 4886285930346234877789) * (4886285930346234877789 : Int) = (126323733725000000000 : Int) * 4886285930346234877789 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082F01AtanReduced - ((q11EdgeS001G017082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (126323733725000000000) (4886285930346234877789) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4886285930346234877789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126323733725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4886285930346234877789 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082F01AtanReduced * ((q11EdgeS001G017082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082F01AtanReduced * ((q11EdgeS001G017082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4886285930346234877789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4886285930346234877789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (126323733725000000000 : Int) * 1 * (4886285930346234877789 : Int) = (126323733725000000000 : Int) * 4886285930346234877789 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082F01AtanReduced - ((q11EdgeS001G017082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082F01AtanReduced * ((q11EdgeS001G017082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (126323733725000000000) (4886285930346234877789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082F01AtanRatio = N3.frac (126323733725000000000) (4886285930346234877789) := rfl
  have hInt35 : (4886285930346234877789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4886285930346234877789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (126323733725000000000 : Int) * 4886285930346234877789 = (126323733725000000000 : Int) * 4886285930346234877789 := rfl
  have hBridge38 : ((q11EdgeS001G017082F01AtanReduced - ((q11EdgeS001G017082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082F01AtanReduced * ((q11EdgeS001G017082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082F01AtanDown_exact : rdn q11EdgeS001G017082F01AtanRatio = q11EdgeS001G017082F01AtanDown := by
  have hBridge1 : q11EdgeS001G017082F01AtanRatio = N3.frac (126323733725000000000) (4886285930346234877789) := rfl
  have hInt2 : 0 < (4886285930346234877789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28425355387 : Int) * 4886285930346234877789 ≤ (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2127083587073162200657 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 < ((28425355387 : Int)+1) * 4886285930346234877789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2759202343273072677131 rfl
  have hBridge5 : (rdn q11EdgeS001G017082F01AtanRatio) = N3.frac (28425355387) 1099511627776 := root129_rdn_cert (28425355387 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28425355387 : Int) * 1099511627776 = (28425355387 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082F01AtanRatio) = q11EdgeS001G017082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082F01AtanUp_exact : rup q11EdgeS001G017082F01AtanRatio = q11EdgeS001G017082F01AtanUp := by
  have hBridge1 : q11EdgeS001G017082F01AtanRatio = N3.frac (126323733725000000000) (4886285930346234877789) := rfl
  have hInt2 : 0 < (4886285930346234877789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28425355388 : Int)-1) * 4886285930346234877789 < (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2127083587073162200656 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 ≤ (28425355388 : Int) * 4886285930346234877789 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2759202343273072677132 rfl
  have hBridge5 : (rup q11EdgeS001G017082F01AtanRatio) = N3.frac (28425355388) 1099511627776 := root129_rup_cert (28425355388 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082F01AtanUp = N3.frac (7106338847) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28425355388 : Int) * 274877906944 = (7106338847 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082F01AtanRatio) = q11EdgeS001G017082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082F01AtanH0 : Rat := ((813227566908005959590647771051542101356552814676218929394824621834855616949186226456467458569769015101844190747440815067383 : Rat) / (315 * 2 ^ 400))
def q11EdgeS001G017082F01AtanH1 : Rat := ((224188742011507685019426704162511152614278085885864935507028427802146928608981883051546310785040753 : Rat) / (315 * 2 ^ 320))
def q11EdgeS001G017082F01AtanH2 : Rat := ((111258252436187279534929567581512528118277167067678222797954470961914078183 : Rat) / (315 * 2 ^ 240))
def q11EdgeS001G017082F01AtanH3 : Rat := ((13146680783665881467308897974753413280130263318989 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G017082F01AtanH4 : Rat := ((1208264728027365970226365 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G017082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082F01AtanP1 : Rat := ((808000828877249919769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G017082F01AtanP2 : Rat := ((652865339466322907842138559198716937013361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G017082F01AtanP3 : Rat := ((527515735434016054318608369305253133618875224985620363731033609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G017082F01AtanP4 : Rat := ((426233151476477047841104152250831454650411051954461669730993613629570082990692516321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G017082F01AtanP5 : Rat := ((344396739687955875114235281562288471268391234875170704706827767488504635709700009670319195304345973049849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G017082F01AtanP6 : Rat := ((278272851130490820979731171628717302820021014403310278504406668818347075831068053751344822688551296444101823669970271487564881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G017082F01AtanH6_exact : hsum (-q11EdgeS001G017082F01AtanDown ^ 2) 6 0 = q11EdgeS001G017082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28425355387 : Int) * (28425355387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01AtanDown ^ 2) = (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) := pow_two q11EdgeS001G017082F01AtanDown
  have hBridge8 : (q11EdgeS001G017082F01AtanDown ^ 2) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F01AtanDown ^ 2)) = N3.frac (-808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082F01AtanH5_exact : hsum (-q11EdgeS001G017082F01AtanDown ^ 2) 5 1 = q11EdgeS001G017082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28425355387 : Int) * (28425355387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01AtanDown ^ 2) = (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) := pow_two q11EdgeS001G017082F01AtanDown
  have hBridge8 : (q11EdgeS001G017082F01AtanDown ^ 2) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F01AtanDown ^ 2)) = N3.frac (-808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-808000828877249919769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH6)) = q11EdgeS001G017082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F01AtanDown ^ 2) 5 0 q11EdgeS001G017082F01AtanH6 q11EdgeS001G017082F01AtanH5 q11EdgeS001G017082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f9c89ceff3828b05 : q11EdgeS001G017082F01AtanH4 = N3.frac (1208264728027365970226365) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanH4_exact : hsum (-q11EdgeS001G017082F01AtanDown ^ 2) 4 2 = q11EdgeS001G017082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28425355387 : Int) * (28425355387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01AtanDown ^ 2) = (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) := pow_two q11EdgeS001G017082F01AtanDown
  have hBridge8 : (q11EdgeS001G017082F01AtanDown ^ 2) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F01AtanDown ^ 2)) = N3.frac (-808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F01AtanH4 = N3.frac (1208264728027365970226365) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9c89ceff3828b05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-808000828877249919769 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-73454620807022719979 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH5) = N3.frac (-73454620807022719979) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-73454620807022719979 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208264728027365970226365 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH5)) = N3.frac (1208264728027365970226365) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208264728027365970226365 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208264728027365970226365 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH5)) = q11EdgeS001G017082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F01AtanDown ^ 2) 4 1 q11EdgeS001G017082F01AtanH5 q11EdgeS001G017082F01AtanH4 q11EdgeS001G017082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1d9793a657b4861d : q11EdgeS001G017082F01AtanH3 = N3.frac (13146680783665881467308897974753413280130263318989) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanH3_exact : hsum (-q11EdgeS001G017082F01AtanDown ^ 2) 3 3 = q11EdgeS001G017082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28425355387 : Int) * (28425355387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01AtanDown ^ 2) = (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) := pow_two q11EdgeS001G017082F01AtanDown
  have hBridge8 : (q11EdgeS001G017082F01AtanDown ^ 2) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F01AtanDown ^ 2)) = N3.frac (-808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F01AtanH3 = N3.frac (13146680783665881467308897974753413280130263318989) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d9793a657b4861d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F01AtanH4 = N3.frac (1208264728027365970226365) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9c89ceff3828b05
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-808000828877249919769 : Int) * (1208264728027365970226365 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-976278901749256646323645670447699539018509685 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH4) = N3.frac (-976278901749256646323645670447699539018509685) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-976278901749256646323645670447699539018509685 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13146680783665881467308897974753413280130263318989 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH4)) = N3.frac (13146680783665881467308897974753413280130263318989) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13146680783665881467308897974753413280130263318989 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13146680783665881467308897974753413280130263318989 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH4)) = q11EdgeS001G017082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F01AtanDown ^ 2) 3 2 q11EdgeS001G017082F01AtanH4 q11EdgeS001G017082F01AtanH3 q11EdgeS001G017082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0227eb1d72c7ecfe : q11EdgeS001G017082F01AtanH2 = N3.frac (111258252436187279534929567581512528118277167067678222797954470961914078183) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanH2_exact : hsum (-q11EdgeS001G017082F01AtanDown ^ 2) 2 4 = q11EdgeS001G017082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28425355387 : Int) * (28425355387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01AtanDown ^ 2) = (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) := pow_two q11EdgeS001G017082F01AtanDown
  have hBridge8 : (q11EdgeS001G017082F01AtanDown ^ 2) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F01AtanDown ^ 2)) = N3.frac (-808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F01AtanH2 = N3.frac (111258252436187279534929567581512528118277167067678222797954470961914078183) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0227eb1d72c7ecfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F01AtanH3 = N3.frac (13146680783665881467308897974753413280130263318989) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d9793a657b4861d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-808000828877249919769 : Int) * (13146680783665881467308897974753413280130263318989 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-10622528970186645763634993058267675770863687097154312741343943904193541 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH3) = N3.frac (-10622528970186645763634993058267675770863687097154312741343943904193541) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-10622528970186645763634993058267675770863687097154312741343943904193541 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111258252436187279534929567581512528118277167067678222797954470961914078183 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH3)) = N3.frac (111258252436187279534929567581512528118277167067678222797954470961914078183) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111258252436187279534929567581512528118277167067678222797954470961914078183 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111258252436187279534929567581512528118277167067678222797954470961914078183 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH3)) = q11EdgeS001G017082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F01AtanDown ^ 2) 2 3 q11EdgeS001G017082F01AtanH3 q11EdgeS001G017082F01AtanH2 q11EdgeS001G017082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cc3439698c6e6762 : q11EdgeS001G017082F01AtanH1 = N3.frac (224188742011507685019426704162511152614278085885864935507028427802146928608981883051546310785040753) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanH1_exact : hsum (-q11EdgeS001G017082F01AtanDown ^ 2) 1 5 = q11EdgeS001G017082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28425355387 : Int) * (28425355387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01AtanDown ^ 2) = (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) := pow_two q11EdgeS001G017082F01AtanDown
  have hBridge8 : (q11EdgeS001G017082F01AtanDown ^ 2) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F01AtanDown ^ 2)) = N3.frac (-808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F01AtanH1 = N3.frac (224188742011507685019426704162511152614278085885864935507028427802146928608981883051546310785040753) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc3439698c6e6762
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F01AtanH2 = N3.frac (111258252436187279534929567581512528118277167067678222797954470961914078183) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0227eb1d72c7ecfe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-808000828877249919769 : Int) * (111258252436187279534929567581512528118277167067678222797954470961914078183 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-89896760187873632050574985291819419005888961583605337410941019186142597985374700864708343299727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH2) = N3.frac (-89896760187873632050574985291819419005888961583605337410941019186142597985374700864708343299727) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-89896760187873632050574985291819419005888961583605337410941019186142597985374700864708343299727 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224188742011507685019426704162511152614278085885864935507028427802146928608981883051546310785040753 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH2)) = N3.frac (224188742011507685019426704162511152614278085885864935507028427802146928608981883051546310785040753) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224188742011507685019426704162511152614278085885864935507028427802146928608981883051546310785040753 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224188742011507685019426704162511152614278085885864935507028427802146928608981883051546310785040753 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH2)) = q11EdgeS001G017082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F01AtanDown ^ 2) 1 4 q11EdgeS001G017082F01AtanH2 q11EdgeS001G017082F01AtanH1 q11EdgeS001G017082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_06270a7d726c90d7 : q11EdgeS001G017082F01AtanH0 = N3.frac (813227566908005959590647771051542101356552814676218929394824621834855616949186226456467458569769015101844190747440815067383) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanH0_exact : hsum (-q11EdgeS001G017082F01AtanDown ^ 2) 0 6 = q11EdgeS001G017082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28425355387 : Int) * (28425355387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F01AtanDown ^ 2) = (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) := pow_two q11EdgeS001G017082F01AtanDown
  have hBridge8 : (q11EdgeS001G017082F01AtanDown ^ 2) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F01AtanDown ^ 2)) = N3.frac (-808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F01AtanH0 = N3.frac (813227566908005959590647771051542101356552814676218929394824621834855616949186226456467458569769015101844190747440815067383) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06270a7d726c90d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F01AtanH1 = N3.frac (224188742011507685019426704162511152614278085885864935507028427802146928608981883051546310785040753) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc3439698c6e6762
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-808000828877249919769 : Int) * (224188742011507685019426704162511152614278085885864935507028427802146928608981883051546310785040753 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-181144689370246150966768129406639057304510064986477146833075475448383986118749851870827713474401800465308423974645346057 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH1) = N3.frac (-181144689370246150966768129406639057304510064986477146833075475448383986118749851870827713474401800465308423974645346057) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-181144689370246150966768129406639057304510064986477146833075475448383986118749851870827713474401800465308423974645346057 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813227566908005959590647771051542101356552814676218929394824621834855616949186226456467458569769015101844190747440815067383 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH1)) = N3.frac (813227566908005959590647771051542101356552814676218929394824621834855616949186226456467458569769015101844190747440815067383) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813227566908005959590647771051542101356552814676218929394824621834855616949186226456467458569769015101844190747440815067383 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813227566908005959590647771051542101356552814676218929394824621834855616949186226456467458569769015101844190747440815067383 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082F01AtanDown ^ 2)) * q11EdgeS001G017082F01AtanH1)) = q11EdgeS001G017082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F01AtanDown ^ 2) 0 5 q11EdgeS001G017082F01AtanH1 q11EdgeS001G017082F01AtanH0 q11EdgeS001G017082F01AtanH1_exact hBridge33
theorem q11EdgeS001G017082F01AtanP0_exact : (q11EdgeS001G017082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G017082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5869c0cb4a36f500 : q11EdgeS001G017082F01AtanP1 = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanP1_exact : (q11EdgeS001G017082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G017082F01AtanP1 = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5869c0cb4a36f500
  have hBridge2 : q11EdgeS001G017082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28425355387 : Int) * (28425355387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F01AtanDown ^ 2) = (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) := pow_two q11EdgeS001G017082F01AtanDown
  have hBridge10 : (q11EdgeS001G017082F01AtanDown ^ 2) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (808000828877249919769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F01AtanP0 * (q11EdgeS001G017082F01AtanDown ^ 2)) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (808000828877249919769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (808000828877249919769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F01AtanP0 * (q11EdgeS001G017082F01AtanDown ^ 2)) = q11EdgeS001G017082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F01AtanDown ^ 2) 0 q11EdgeS001G017082F01AtanP0 q11EdgeS001G017082F01AtanP1 q11EdgeS001G017082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1f450ccf8ca95b2d : q11EdgeS001G017082F01AtanP2 = N3.frac (652865339466322907842138559198716937013361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanP2_exact : (q11EdgeS001G017082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G017082F01AtanP2 = N3.frac (652865339466322907842138559198716937013361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f450ccf8ca95b2d
  have hBridge2 : q11EdgeS001G017082F01AtanP1 = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5869c0cb4a36f500
  have hBridge3 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28425355387 : Int) * (28425355387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F01AtanDown ^ 2) = (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) := pow_two q11EdgeS001G017082F01AtanDown
  have hBridge10 : (q11EdgeS001G017082F01AtanDown ^ 2) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (808000828877249919769 : Int) * (808000828877249919769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (652865339466322907842138559198716937013361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F01AtanP1 * (q11EdgeS001G017082F01AtanDown ^ 2)) = N3.frac (652865339466322907842138559198716937013361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (652865339466322907842138559198716937013361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (652865339466322907842138559198716937013361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F01AtanP1 * (q11EdgeS001G017082F01AtanDown ^ 2)) = q11EdgeS001G017082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F01AtanDown ^ 2) 1 q11EdgeS001G017082F01AtanP1 q11EdgeS001G017082F01AtanP2 q11EdgeS001G017082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8e7244ec25e3f1e1 : q11EdgeS001G017082F01AtanP3 = N3.frac (527515735434016054318608369305253133618875224985620363731033609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanP3_exact : (q11EdgeS001G017082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G017082F01AtanP3 = N3.frac (527515735434016054318608369305253133618875224985620363731033609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e7244ec25e3f1e1
  have hBridge2 : q11EdgeS001G017082F01AtanP2 = N3.frac (652865339466322907842138559198716937013361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f450ccf8ca95b2d
  have hBridge3 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28425355387 : Int) * (28425355387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F01AtanDown ^ 2) = (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) := pow_two q11EdgeS001G017082F01AtanDown
  have hBridge10 : (q11EdgeS001G017082F01AtanDown ^ 2) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (652865339466322907842138559198716937013361 : Int) * (808000828877249919769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (527515735434016054318608369305253133618875224985620363731033609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F01AtanP2 * (q11EdgeS001G017082F01AtanDown ^ 2)) = N3.frac (527515735434016054318608369305253133618875224985620363731033609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (527515735434016054318608369305253133618875224985620363731033609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (527515735434016054318608369305253133618875224985620363731033609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F01AtanP2 * (q11EdgeS001G017082F01AtanDown ^ 2)) = q11EdgeS001G017082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F01AtanDown ^ 2) 2 q11EdgeS001G017082F01AtanP2 q11EdgeS001G017082F01AtanP3 q11EdgeS001G017082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_335287f61b695bd8 : q11EdgeS001G017082F01AtanP4 = N3.frac (426233151476477047841104152250831454650411051954461669730993613629570082990692516321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanP4_exact : (q11EdgeS001G017082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G017082F01AtanP4 = N3.frac (426233151476477047841104152250831454650411051954461669730993613629570082990692516321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_335287f61b695bd8
  have hBridge2 : q11EdgeS001G017082F01AtanP3 = N3.frac (527515735434016054318608369305253133618875224985620363731033609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e7244ec25e3f1e1
  have hBridge3 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28425355387 : Int) * (28425355387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F01AtanDown ^ 2) = (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) := pow_two q11EdgeS001G017082F01AtanDown
  have hBridge10 : (q11EdgeS001G017082F01AtanDown ^ 2) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (527515735434016054318608369305253133618875224985620363731033609 : Int) * (808000828877249919769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (426233151476477047841104152250831454650411051954461669730993613629570082990692516321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F01AtanP3 * (q11EdgeS001G017082F01AtanDown ^ 2)) = N3.frac (426233151476477047841104152250831454650411051954461669730993613629570082990692516321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (426233151476477047841104152250831454650411051954461669730993613629570082990692516321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (426233151476477047841104152250831454650411051954461669730993613629570082990692516321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F01AtanP3 * (q11EdgeS001G017082F01AtanDown ^ 2)) = q11EdgeS001G017082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F01AtanDown ^ 2) 3 q11EdgeS001G017082F01AtanP3 q11EdgeS001G017082F01AtanP4 q11EdgeS001G017082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6c79956b3afd61f8 : q11EdgeS001G017082F01AtanP5 = N3.frac (344396739687955875114235281562288471268391234875170704706827767488504635709700009670319195304345973049849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanP5_exact : (q11EdgeS001G017082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G017082F01AtanP5 = N3.frac (344396739687955875114235281562288471268391234875170704706827767488504635709700009670319195304345973049849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c79956b3afd61f8
  have hBridge2 : q11EdgeS001G017082F01AtanP4 = N3.frac (426233151476477047841104152250831454650411051954461669730993613629570082990692516321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_335287f61b695bd8
  have hBridge3 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28425355387 : Int) * (28425355387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F01AtanDown ^ 2) = (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) := pow_two q11EdgeS001G017082F01AtanDown
  have hBridge10 : (q11EdgeS001G017082F01AtanDown ^ 2) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (426233151476477047841104152250831454650411051954461669730993613629570082990692516321 : Int) * (808000828877249919769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (344396739687955875114235281562288471268391234875170704706827767488504635709700009670319195304345973049849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F01AtanP4 * (q11EdgeS001G017082F01AtanDown ^ 2)) = N3.frac (344396739687955875114235281562288471268391234875170704706827767488504635709700009670319195304345973049849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (344396739687955875114235281562288471268391234875170704706827767488504635709700009670319195304345973049849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (344396739687955875114235281562288471268391234875170704706827767488504635709700009670319195304345973049849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F01AtanP4 * (q11EdgeS001G017082F01AtanDown ^ 2)) = q11EdgeS001G017082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F01AtanDown ^ 2) 4 q11EdgeS001G017082F01AtanP4 q11EdgeS001G017082F01AtanP5 q11EdgeS001G017082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_05a50b33315014ea : q11EdgeS001G017082F01AtanP6 = N3.frac (278272851130490820979731171628717302820021014403310278504406668818347075831068053751344822688551296444101823669970271487564881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanP6_exact : (q11EdgeS001G017082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G017082F01AtanP6 = N3.frac (278272851130490820979731171628717302820021014403310278504406668818347075831068053751344822688551296444101823669970271487564881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_05a50b33315014ea
  have hBridge2 : q11EdgeS001G017082F01AtanP5 = N3.frac (344396739687955875114235281562288471268391234875170704706827767488504635709700009670319195304345973049849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c79956b3afd61f8
  have hBridge3 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28425355387 : Int) * (28425355387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (808000828877249919769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F01AtanDown ^ 2) = (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanDown) := pow_two q11EdgeS001G017082F01AtanDown
  have hBridge10 : (q11EdgeS001G017082F01AtanDown ^ 2) = N3.frac (808000828877249919769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (344396739687955875114235281562288471268391234875170704706827767488504635709700009670319195304345973049849 : Int) * (808000828877249919769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (278272851130490820979731171628717302820021014403310278504406668818347075831068053751344822688551296444101823669970271487564881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F01AtanP5 * (q11EdgeS001G017082F01AtanDown ^ 2)) = N3.frac (278272851130490820979731171628717302820021014403310278504406668818347075831068053751344822688551296444101823669970271487564881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278272851130490820979731171628717302820021014403310278504406668818347075831068053751344822688551296444101823669970271487564881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (278272851130490820979731171628717302820021014403310278504406668818347075831068053751344822688551296444101823669970271487564881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F01AtanP5 * (q11EdgeS001G017082F01AtanDown ^ 2)) = q11EdgeS001G017082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F01AtanDown ^ 2) 5 q11EdgeS001G017082F01AtanP5 q11EdgeS001G017082F01AtanP6 q11EdgeS001G017082F01AtanP5_exact hBridge19
def q11EdgeS001G017082F01AtanSeries : QI := ⟨((27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411 : Rat) / (315 * 2 ^ 520)), ((27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821 : Rat) / (315 * 2 ^ 520))⟩
def q11EdgeS001G017082F01AtanShifted : QI := ⟨((27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411 : Rat) / (315 * 2 ^ 520)), ((27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821 : Rat) / (315 * 2 ^ 520))⟩
def q11EdgeS001G017082F01AtanPositive : QI := ⟨((31860503454865658642111124218948518573739724002156960526779173719390333950989508474419310022222582520114485830050505999685530857479145949109086084379851673541247152039127399 : Rat) / (6008148193359375 * 2 ^ 520)), ((31860503454884414570134250758305770935009347810682215035242235819972332645981931710928958219909533022424957398326921622517920449651126563832320748069498668349680723802723993 : Rat) / (6008148193359375 * 2 ^ 520))⟩
def q11EdgeS001G017082F01AtanValue : QI := ⟨((1698689801067 : Rat) / 1099511627776), ((1698689801069 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e871fb1f5d3edbee : q11EdgeS001G017082F01AtanSeries.lo = N3.frac (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9400bde70f97b7c5 : q11EdgeS001G017082F01AtanSeries.hi = N3.frac (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanSeries_exact : atser q11EdgeS001G017082F01AtanRatio = q11EdgeS001G017082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082F01AtanRatio q11EdgeS001G017082F01AtanDown q11EdgeS001G017082F01AtanUp q11EdgeS001G017082F01AtanH0 q11EdgeS001G017082F01AtanP6 q11EdgeS001G017082F01AtanSeries
    q11EdgeS001G017082F01AtanDown_exact q11EdgeS001G017082F01AtanUp_exact q11EdgeS001G017082F01AtanH0_exact q11EdgeS001G017082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F01AtanDown = N3.frac (28425355387) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082F01AtanUp = N3.frac (7106338847) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G017082F01AtanH0 = N3.frac (813227566908005959590647771051542101356552814676218929394824621834855616949186226456467458569769015101844190747440815067383) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06270a7d726c90d7
  have hBridge7 : q11EdgeS001G017082F01AtanP6 = N3.frac (278272851130490820979731171628717302820021014403310278504406668818347075831068053751344822688551296444101823669970271487564881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_05a50b33315014ea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28425355387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28425355387 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (28425355387 : Int) * (813227566908005959590647771051542101356552814676218929394824621834855616949186226456467458569769015101844190747440815067383 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (23116282599865390136878123933679494925452788558406672405464550714193650935613759207470549194446382988770891121097422329039306127042221 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanH0) = N3.frac (23116282599865390136878123933679494925452788558406672405464550714193650935613759207470549194446382988770891121097422329039306127042221) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28425355387 : Int) * (278272851130490820979731171628717302820021014403310278504406668818347075831068053751344822688551296444101823669970271487564881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7910004687937946298090254077268180947615194633222340415717706406734326976410347803664395114104571417603183717833713566758904893645363947 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanP6) = N3.frac (7910004687937946298090254077268180947615194633222340415717706406734326976410347803664395114104571417603183717833713566758904893645363947) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7910004687937946298090254077268180947615194633222340415717706406734326976410347803664395114104571417603183717833713566758904893645363947 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (608461899072149715237711852097552380585784202555564647362900492825717459723872907974184239546505493661783362910285658981454222588104919 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanP6) / (13 : Rat)) = N3.frac (608461899072149715237711852097552380585784202555564647362900492825717459723872907974184239546505493661783362910285658981454222588104919) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : ((23116282599865390136878123933679494925452788558406672405464550714193650935613759207470549194446382988770891121097422329039306127042221 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (608461899072149715237711852097552380585784202555564647362900492825717459723872907974184239546505493661783362910285658981454222588104919 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanH0) - ((q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanP6) / (13 : Rat))) = N3.frac (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt37 : ((23116282599865390136878123933679494925452788558406672405464550714193650935613759207470549194446382988770891121097422329039306127042221 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (608461899072149715237711852097552380585784202555564647362900492825717459723872907974184239546505493661783362910285658981454222588104919 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (27945870888485657757801574810174402243886340380974634788852146301109257430203582088547253250919404075103053699002951736908507870101653301611917480040874506381 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanH0) + ((q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanP6) / (13 : Rat))) = N3.frac (27945870888485657757801574810174402243886340380974634788852146301109257430203582088547253250919404075103053699002951736908507870101653301611917480040874506381) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7106338847 : Int) * 1099511627776 - (28425355387 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G017082F01AtanUp - q11EdgeS001G017082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt47 : ((27945870888485657757801574810174402243886340380974634788852146301109257430203582088547253250919404075103053699002951736908507870101653301611917480040874506381 : Int) * 1099511627776 + (1 : Int) * ((315 * 2 ^ 520 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821 : Int) * ((315 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanH0) + ((q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G017082F01AtanUp - q11EdgeS001G017082F01AtanDown)) = N3.frac (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082F01AtanSeries.lo = N3.frac (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e871fb1f5d3edbee
  have hBridge52 : q11EdgeS001G017082F01AtanSeries.hi = N3.frac (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9400bde70f97b7c5
  have hInt53 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt54 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt55 : (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanH0) - ((q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanP6) / (13 : Rat))) = q11EdgeS001G017082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt58 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt59 : (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanH0) + ((q11EdgeS001G017082F01AtanDown * q11EdgeS001G017082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G017082F01AtanUp - q11EdgeS001G017082F01AtanDown)) = q11EdgeS001G017082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ff7d03e86b43d3bf : q11EdgeS001G017082F01AtanShifted.lo = N3.frac (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26e6c850ddfe7861 : q11EdgeS001G017082F01AtanShifted.hi = N3.frac (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanShifted_exact : atanS q11EdgeS001G017082F01AtanReduced = q11EdgeS001G017082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082F01AtanReduced q11EdgeS001G017082F01AtanRatio q11EdgeS001G017082F01AtanIndex q11EdgeS001G017082F01AtanSeries q11EdgeS001G017082F01AtanShifted
    q11EdgeS001G017082F01AtanIndex_exact q11EdgeS001G017082F01AtanRatio_exact q11EdgeS001G017082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F01AtanSeries.lo = N3.frac (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e871fb1f5d3edbee
  have hBridge5 : q11EdgeS001G017082F01AtanSeries.hi = N3.frac (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9400bde70f97b7c5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt8 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt9 : ((0 : Int) * ((315 * 2 ^ 520 : Nat) : Int) + (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411 : Int) * 1) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411 : Int) * 1 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082F01AtanSeries.lo) = N3.frac (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt13 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : ((0 : Int) * ((315 * 2 ^ 520 : Nat) : Int) + (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821 : Int) * 1) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821 : Int) * 1 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082F01AtanSeries.hi) = N3.frac (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082F01AtanShifted.lo = N3.frac (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff7d03e86b43d3bf
  have hBridge17 : q11EdgeS001G017082F01AtanShifted.hi = N3.frac (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26e6c850ddfe7861
  have hInt18 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt19 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt20 : (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082F01AtanSeries.lo) = q11EdgeS001G017082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt24 : (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082F01AtanSeries.hi) = q11EdgeS001G017082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7cd78bca70ff031b : q11EdgeS001G017082F01AtanPositive.lo = N3.frac (31860503454865658642111124218948518573739724002156960526779173719390333950989508474419310022222582520114485830050505999685530857479145949109086084379851673541247152039127399) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de0bde587e144ad4 : q11EdgeS001G017082F01AtanPositive.hi = N3.frac (31860503454884414570134250758305770935009347810682215035242235819972332645981931710928958219909533022424957398326921622517920449651126563832320748069498668349680723802723993) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F01AtanPositive_exact : atanP q11EdgeS001G017082F01AtanMagnitude = q11EdgeS001G017082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082F01AtanMagnitude q11EdgeS001G017082F01AtanReduced q11EdgeS001G017082F01AtanShifted q11EdgeS001G017082F01AtanPositive
    q11EdgeS001G017082F01AtanReduced_exact q11EdgeS001G017082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F01AtanMagnitude = N3.frac (4886285930346234877789) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (1 : Int) * 126323733725000000000 < (4886285930346234877789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4759962196621234877788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082F01AtanShifted.lo = N3.frac (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff7d03e86b43d3bf
  have hBridge24 : q11EdgeS001G017082F01AtanShifted.hi = N3.frac (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26e6c850ddfe7861
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt33 : ((157079632679489661923 : Int) * ((315 * 2 ^ 520 : Nat) : Int) - (27945870889469008551151112363059605371271187767285443203791612213629891872485574186275479421257300497568053669918297220211750956313719413950893289912355911821 : Int) * 100000000000000000000) * (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) = (31860503454865658642111124218948518573739724002156960526779173719390333950989508474419310022222582520114485830050505999685530857479145949109086084379851673541247152039127399 : Int) * 100000000000000000000 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082F01AtanShifted.hi) = N3.frac (31860503454865658642111124218948518573739724002156960526779173719390333950989508474419310022222582520114485830050505999685530857479145949109086084379851673541247152039127399) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt42 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt43 : ((314159265358979323847 : Int) * ((315 * 2 ^ 520 : Nat) : Int) - (27945870888485657757418243813758947923286581914153176789083102253499251702364954778067051251293364143079317628088653275901584351468173336453601319810368407411 : Int) * 200000000000000000000) * (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) = (31860503454884414570134250758305770935009347810682215035242235819972332645981931710928958219909533022424957398326921622517920449651126563832320748069498668349680723802723993 : Int) * 200000000000000000000 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082F01AtanShifted.lo) = N3.frac (31860503454884414570134250758305770935009347810682215035242235819972332645981931710928958219909533022424957398326921622517920449651126563832320748069498668349680723802723993) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082F01AtanPositive.lo = N3.frac (31860503454865658642111124218948518573739724002156960526779173719390333950989508474419310022222582520114485830050505999685530857479145949109086084379851673541247152039127399) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cd78bca70ff031b
  have hBridge46 : q11EdgeS001G017082F01AtanPositive.hi = N3.frac (31860503454884414570134250758305770935009347810682215035242235819972332645981931710928958219909533022424957398326921622517920449651126563832320748069498668349680723802723993) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de0bde587e144ad4
  have hInt47 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt48 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt49 : (31860503454865658642111124218948518573739724002156960526779173719390333950989508474419310022222582520114485830050505999685530857479145949109086084379851673541247152039127399 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) = (31860503454865658642111124218948518573739724002156960526779173719390333950989508474419310022222582520114485830050505999685530857479145949109086084379851673541247152039127399 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082F01AtanShifted.hi) = q11EdgeS001G017082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt52 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt53 : (31860503454884414570134250758305770935009347810682215035242235819972332645981931710928958219909533022424957398326921622517920449651126563832320748069498668349680723802723993 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) = (31860503454884414570134250758305770935009347810682215035242235819972332645981931710928958219909533022424957398326921622517920449651126563832320748069498668349680723802723993 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082F01AtanShifted.lo) = q11EdgeS001G017082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082F01AtanValue_exact : atanI q11EdgeS001G017082F01AtanArgument = q11EdgeS001G017082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082F01AtanArgument q11EdgeS001G017082F01AtanMagnitude q11EdgeS001G017082F01AtanPositive q11EdgeS001G017082F01AtanValue
    q11EdgeS001G017082F01AtanMagnitude_exact q11EdgeS001G017082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F01AtanArgument = N3.frac (4886285930346234877789) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (0 : Int) * 126323733725000000000 ≤ (4886285930346234877789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886285930346234877789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082F01AtanPositive.lo = N3.frac (31860503454865658642111124218948518573739724002156960526779173719390333950989508474419310022222582520114485830050505999685530857479145949109086084379851673541247152039127399) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cd78bca70ff031b
  have hBridge10 : q11EdgeS001G017082F01AtanPositive.hi = N3.frac (31860503454884414570134250758305770935009347810682215035242235819972332645981931710928958219909533022424957398326921622517920449651126563832320748069498668349680723802723993) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de0bde587e144ad4
  have hInt11 : 0 < ((6008148193359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt12 : (1698689801067 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) ≤ (31860503454865658642111124218948518573739724002156960526779173719390333950989508474419310022222582520114485830050505999685530857479145949109086084379851673541247152039127399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9606455802022164801109077449468990902835038744651713615941665149937641986627285701761047015810133007301362115832347916097386615427334034344028505989996815665124117131034624 rfl
  have hInt13 : (31860503454865658642111124218948518573739724002156960526779173719390333950989508474419310022222582520114485830050505999685530857479145949109086084379851673541247152039127399 : Int) * 1099511627776 < ((1698689801067 : Int)+1) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11015905027723528979974017640544883756129806145419594557803070469068000930722163994003554565843063182749223994171280531260682100811743941891941217823071984334875882868965375 rfl
  have hBridge14 : (rdn q11EdgeS001G017082F01AtanPositive.lo) = N3.frac (1698689801067) 1099511627776 := root129_rdn_cert (1698689801067 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6008148193359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt16 : ((1698689801069 : Int)-1) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) < (31860503454884414570134250758305770935009347810682215035242235819972332645981931710928958219909533022424957398326921622517920449651126563832320748069498668349680723802723993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9606455923433826081544254889838807978637324459484583622484151625559011830727358573880030303084379783020040176986271573554510931449112859539748122824345798222926246280429567 rfl
  have hInt17 : (31860503454884414570134250758305770935009347810682215035242235819972332645981931710928958219909533022424957398326921622517920449651126563832320748069498668349680723802723993 : Int) * 1099511627776 ≤ (1698689801069 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11015904906311867699538840200175066680327520430586724551260583993446631086622091121884571278568816407030545933017356873803557784789965116696221600988723001777073753719570432 rfl
  have hBridge18 : (rup q11EdgeS001G017082F01AtanPositive.hi) = N3.frac (1698689801069) 1099511627776 := root129_rup_cert (1698689801069 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082F01AtanValue.lo = N3.frac (1698689801067) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G017082F01AtanValue.hi = N3.frac (1698689801069) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698689801067 : Int) * 1099511627776 = (1698689801067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082F01AtanPositive.lo) = q11EdgeS001G017082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698689801069 : Int) * 1099511627776 = (1698689801069 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082F01AtanPositive.hi) = q11EdgeS001G017082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082F01 : EV := ⟨⟨((861405149109 : Rat) / 549755813888), ((1722810298225 : Rat) / 1099511627776)⟩, ⟨((2994360263121 : Rat) / 2199023255552), ((748590065781 : Rat) / 549755813888)⟩, ⟨((1698689801067 : Rat) / 1099511627776), ((1698689801069 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G017082F01AtU_exact : edge q11EdgeS001G017082F01U q11EdgeS001G017082Y = q11EdgeS001G017082F01 := by
  refine q11Edge082_exact q11EdgeS001G017082F01U q11EdgeS001G017082Y q11EdgeS001G017082F01LogArgument q11EdgeS001G017082F01AtanArgument q11EdgeS001G017082F01LogValue q11EdgeS001G017082F01AtanValue q11EdgeS001G017082F01
    q11EdgeS001G017082F01LogArgument_exact q11EdgeS001G017082F01AtanArgument_exact q11EdgeS001G017082F01LogValue_exact q11EdgeS001G017082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F01U = N3.frac (4886285930346234877789) (1252434383128044805000) := rfl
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
  have hInt18 : (0 : Int) * 1252434383128044805000 ≤ (4886285930346234877789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886285930346234877789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082F01LogValue.lo = N3.frac (2994360263121) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G017082F01LogValue.hi = N3.frac (748590065781) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2994360263121 : Int) * (2199023255552 : Int) = (2994360263121 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.lo) = N3.frac (2994360263121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748590065781 : Int) * (549755813888 : Int) = (748590065781 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.hi) = N3.frac (748590065781) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082F01AtanValue.lo = N3.frac (1698689801067) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G017082F01AtanValue.hi = N3.frac (1698689801069) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2994360263121 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (795337007569 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.lo) - (1 : Rat)) = N3.frac (795337007569) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (211856333427037996027970846720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4886285930346234877789 : Int) * (795337007569 : Int) * (211856333427037996027970846720000 : Int) = (298941848459083201214363206383457 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.lo) - (1 : Rat))) = N3.frac (298941848459083201214363206383457) (211856333427037996027970846720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (1698689801067 : Int) * (4303331772736709294318157824 : Int) = (670577619098002902764296875 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082F01AtanValue.lo) = N3.frac (670577619098002902764296875) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (211856333427037996027970846720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((298941848459083201214363206383457 : Int) * 4303331772736709294318157824 + (670577619098002902764296875 : Int) * 211856333427037996027970846720000) * (2754132334551493948363621007360000 : Int) = (4315413706190803473555871682984941 : Int) * 211856333427037996027970846720000 * 4303331772736709294318157824 := rfl
  have hBridge57 : ((q11EdgeS001G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F01AtanValue.lo)) = N3.frac (4315413706190803473555871682984941) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748590065781 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (198834251893 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.hi) - (1 : Rat)) = N3.frac (198834251893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688533083637873487090905251840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4886285930346234877789 : Int) * (198834251893 : Int) * (688533083637873487090905251840000 : Int) = (971561007495685118394440096904577 : Int) * 1252434383128044805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.hi) - (1 : Rat))) = N3.frac (971561007495685118394440096904577) (688533083637873487090905251840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (1698689801069 : Int) * (4303331772736709294318157824 : Int) = (670577619098792426100078125 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082F01AtanValue.hi) = N3.frac (670577619098792426100078125) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688533083637873487090905251840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688533083637873487090905251840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((971561007495685118394440096904577 : Int) * 4303331772736709294318157824 + (670577619098792426100078125 : Int) * 688533083637873487090905251840000) * (688533083637873487090905251840000 : Int) = (1078853426551491906570452596904577 : Int) * 688533083637873487090905251840000 * 4303331772736709294318157824 := rfl
  have hBridge77 : ((q11EdgeS001G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F01AtanValue.hi)) = N3.frac (1078853426551491906570452596904577) (688533083637873487090905251840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2754132334551493948363621007360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1722810298218 : Int) * 2754132334551493948363621007360000 ≤ (4315413706190803473555871682984941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215501192979244249145948520841216 rfl
  have hInt80 : (4315413706190803473555871682984941 : Int) * 1099511627776 < ((1722810298218 : Int)+1) * 2754132334551493948363621007360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2538631141572249699217672486518783 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F01AtanValue.lo))) = N3.frac (1722810298218) 1099511627776 := root129_rdn_cert (1722810298218 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688533083637873487090905251840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1722810298225 : Int)-1) * 688533083637873487090905251840000 < (1078853426551491906570452596904577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90967358302753326999611482570751 rfl
  have hInt84 : (1078853426551491906570452596904577 : Int) * 1099511627776 ≤ (1722810298225 : Int) * 688533083637873487090905251840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 597565725335120160091293769269248 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F01AtanValue.hi))) = N3.frac (1722810298225) 1099511627776 := root129_rup_cert (1722810298225 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082F01.g.lo = N3.frac (861405149109) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1722810298218 : Int) * 549755813888 = (861405149109 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F01AtanValue.lo))) = q11EdgeS001G017082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082F01.g.hi = N3.frac (1722810298225) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1722810298225 : Int) * 1099511627776 = (1722810298225 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F01AtanValue.hi))) = q11EdgeS001G017082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082F01.l.lo = N3.frac (2994360263121) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2994360263121 : Int) * 2199023255552 = (2994360263121 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.lo) = q11EdgeS001G017082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082F01.l.hi = N3.frac (748590065781) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748590065781 : Int) * 549755813888 = (748590065781 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F01LogValue.hi) = q11EdgeS001G017082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082F01.a.lo = N3.frac (1698689801067) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1698689801067 : Int) * 1099511627776 = (1698689801067 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G017082F01AtanValue.lo = q11EdgeS001G017082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082F01.a.hi = N3.frac (1698689801069) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1698689801069 : Int) * 1099511627776 = (1698689801069 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G017082F01AtanValue.hi = q11EdgeS001G017082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082F01_exact : edge (q11EdgeS001G017082X + frequencyEdge 1) q11EdgeS001G017082Y = q11EdgeS001G017082F01 := by
  rw [q11EdgeS001G017082F01U_exact]
  exact q11EdgeS001G017082F01AtU_exact

end Li2Lean.P0.Q11Data
end
