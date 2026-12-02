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
def q11EdgeS001G017082F00U : Rat := ((3633851547218190072789 : Rat) / 1252434383128044805000)
def q11EdgeS001G017082F00LogArgument : Rat := ((13220834752922258578511932417029669118238521 : Rat) / 1568591884041326121709456102087488025000000)
def q11EdgeS001G017082F00AtanArgument : Rat := ((519121649602598581827 : Rat) / 18046247675000000000)
theorem q11EdgeS001G017082F00U_exact : q11EdgeS001G017082X + frequencyEdge 0 = q11EdgeS001G017082F00U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 2 + (1 : Int) * 1252434383128044805000) * (1252434383128044805000 : Int) = (3633851547218190072789 : Int) * 1252434383128044805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G017082X + frequencyEdge 0) = N3.frac (3633851547218190072789) (1252434383128044805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082F00U = N3.frac (3633851547218190072789) (1252434383128044805000) := rfl
  have hInt9 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633851547218190072789 : Int) * 1252434383128044805000 = (3633851547218190072789 : Int) * 1252434383128044805000 := rfl
  have hBridge12 : (q11EdgeS001G017082X + frequencyEdge 0) = q11EdgeS001G017082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082F00LogArgument_exact : q11EdgeS001G017082F00U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082F00LogArgument := by
  have hBridge1 : q11EdgeS001G017082F00U = N3.frac (3633851547218190072789) (1252434383128044805000) := rfl
  have hInt2 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633851547218190072789 : Int) * (3633851547218190072789 : Int) * (1568591884041326121709456102087488025000000 : Int) = (13204877067220033876136307417029669118238521 : Int) * 1252434383128044805000 * 1252434383128044805000 := rfl
  have hBridge6 : (q11EdgeS001G017082F00U * q11EdgeS001G017082F00U) = N3.frac (13204877067220033876136307417029669118238521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00U ^ 2) = (q11EdgeS001G017082F00U * q11EdgeS001G017082F00U) := pow_two q11EdgeS001G017082F00U
  have hBridge8 : (q11EdgeS001G017082F00U ^ 2) = N3.frac (13204877067220033876136307417029669118238521) (1568591884041326121709456102087488025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13204877067220033876136307417029669118238521 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 1568591884041326121709456102087488025000000) * (1568591884041326121709456102087488025000000 : Int) = (13220834752922258578511932417029669118238521 : Int) * 1568591884041326121709456102087488025000000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082F00U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (13220834752922258578511932417029669118238521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082F00LogArgument = N3.frac (13220834752922258578511932417029669118238521) (1568591884041326121709456102087488025000000) := rfl
  have hInt23 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13220834752922258578511932417029669118238521 : Int) * 1568591884041326121709456102087488025000000 = (13220834752922258578511932417029669118238521 : Int) * 1568591884041326121709456102087488025000000 := rfl
  have hBridge26 : ((q11EdgeS001G017082F00U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082F00AtanArgument_exact : q11EdgeS001G017082F00U / q11EdgeS001G017082Y = q11EdgeS001G017082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G017082F00U = N3.frac (3633851547218190072789) (1252434383128044805000) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18046247675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633851547218190072789 : Int) * 250486876625608961 * (18046247675000000000 : Int) = (519121649602598581827 : Int) * 1252434383128044805000 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082F00U / q11EdgeS001G017082Y) = N3.frac (519121649602598581827) (18046247675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082F00AtanArgument = N3.frac (519121649602598581827) (18046247675000000000) := rfl
  have hInt10 : (18046247675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (18046247675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (519121649602598581827 : Int) * 18046247675000000000 = (519121649602598581827 : Int) * 18046247675000000000 := rfl
  have hBridge13 : (q11EdgeS001G017082F00U / q11EdgeS001G017082Y) = q11EdgeS001G017082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082F00LogK : Int := 3
def q11EdgeS001G017082F00LogDown : Rat := ((1158400544433 : Rat) / 1099511627776)
def q11EdgeS001G017082F00LogUp : Rat := ((579200272217 : Rat) / 549755813888)
def q11EdgeS001G017082F00LogY : Rat := ((58888916657 : Rat) / 2257912172209)
theorem q11EdgeS001G017082F00LogK_exact : logRed q11EdgeS001G017082F00LogArgument = q11EdgeS001G017082F00LogK := by
  have hBridge1 : q11EdgeS001G017082F00LogArgument = N3.frac (13220834752922258578511932417029669118238521) (1568591884041326121709456102087488025000000) := rfl
  have hInt2 : (1568591884041326121709456102087488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-360648286617463780228203595755895564696119 : Int) * 13220834752922258578511932417029669118238521 + (3039714440578103260776267506500392867388957 : Int) * 1568591884041326121709456102087488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082F00LogArgument.num = (13220834752922258578511932417029669118238521 : Int) ∧ q11EdgeS001G017082F00LogArgument.den = (1568591884041326121709456102087488025000000 : Nat) := N3.canonical hInt2 (-360648286617463780228203595755895564696119) (3039714440578103260776267506500392867388957) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13220834752922258578511932417029669118238521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13220834752922258578511932417029669118238521 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13220834752922258578511932417029669118238521 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1568591884041326121709456102087488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1568591884041326121709456102087488025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1568591884041326121709456102087488025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12548735072330608973675648816699904200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13220834752922258578511932417029669118238521 : Int) * 1 * (12548735072330608973675648816699904200000000 : Int) = (13220834752922258578511932417029669118238521 : Int) * 1568591884041326121709456102087488025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082F00LogArgument / pow2z (3 : Int)) = N3.frac (13220834752922258578511932417029669118238521) (12548735072330608973675648816699904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12548735072330608973675648816699904200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12548735072330608973675648816699904199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13220834752922258578511932417029669118238521 : Int) * 3 ≤ (4 : Int) * 12548735072330608973675648816699904200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10532436030555660159166798015710609445284437 rfl
  have hBridge42 : (q11EdgeS001G017082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12548735072330608973675648816699904200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12548735072330608973675648816699904199999999 rfl
  have hInt45 : (2 : Int) * 12548735072330608973675648816699904200000000 ≤ (13220834752922258578511932417029669118238521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14565034114105557788184499617689198954715563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G017082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G017082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13220834752922258578511932417029669118238521 : Int) - (Nat.log2 1568591884041326121709456102087488025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G017082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G017082F00LogDown_exact : rdn (q11EdgeS001G017082F00LogArgument / pow2z q11EdgeS001G017082F00LogK) = q11EdgeS001G017082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G017082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G017082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F00LogArgument = N3.frac (13220834752922258578511932417029669118238521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12548735072330608973675648816699904200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13220834752922258578511932417029669118238521 : Int) * 1 * (12548735072330608973675648816699904200000000 : Int) = (13220834752922258578511932417029669118238521 : Int) * 1568591884041326121709456102087488025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F00LogArgument / pow2z q11EdgeS001G017082F00LogK) = N3.frac (13220834752922258578511932417029669118238521) (12548735072330608973675648816699904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12548735072330608973675648816699904200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1158400544433 : Int) * 12548735072330608973675648816699904200000000 ≤ (13220834752922258578511932417029669118238521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9804233165727753267912307422171515936759296 rfl
  have hInt18 : (13220834752922258578511932417029669118238521 : Int) * 1099511627776 < ((1158400544433 : Int)+1) * 12548735072330608973675648816699904200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2744501906602855705763341394528388263240703 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082F00LogArgument / pow2z q11EdgeS001G017082F00LogK)) = N3.frac (1158400544433) 1099511627776 := root129_rdn_cert (1158400544433 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082F00LogDown = N3.frac (1158400544433) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158400544433 : Int) * 1099511627776 = (1158400544433 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082F00LogArgument / pow2z q11EdgeS001G017082F00LogK)) = q11EdgeS001G017082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082F00LogUp_exact : rup (q11EdgeS001G017082F00LogArgument / pow2z q11EdgeS001G017082F00LogK) = q11EdgeS001G017082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G017082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G017082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F00LogArgument = N3.frac (13220834752922258578511932417029669118238521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12548735072330608973675648816699904200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13220834752922258578511932417029669118238521 : Int) * 1 * (12548735072330608973675648816699904200000000 : Int) = (13220834752922258578511932417029669118238521 : Int) * 1568591884041326121709456102087488025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F00LogArgument / pow2z q11EdgeS001G017082F00LogK) = N3.frac (13220834752922258578511932417029669118238521) (12548735072330608973675648816699904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12548735072330608973675648816699904200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1158400544434 : Int)-1) * 12548735072330608973675648816699904200000000 < (13220834752922258578511932417029669118238521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9804233165727753267912307422171515936759295 rfl
  have hInt18 : (13220834752922258578511932417029669118238521 : Int) * 1099511627776 ≤ (1158400544434 : Int) * 12548735072330608973675648816699904200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2744501906602855705763341394528388263240704 rfl
  have hBridge19 : (rup (q11EdgeS001G017082F00LogArgument / pow2z q11EdgeS001G017082F00LogK)) = N3.frac (1158400544434) 1099511627776 := root129_rup_cert (1158400544434 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082F00LogUp = N3.frac (579200272217) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158400544434 : Int) * 549755813888 = (579200272217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082F00LogArgument / pow2z q11EdgeS001G017082F00LogK)) = q11EdgeS001G017082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082F00LogY_exact : logCoordinate q11EdgeS001G017082F00LogDown = q11EdgeS001G017082F00LogY := by
  have hBridge1 : q11EdgeS001G017082F00LogDown = N3.frac (1158400544433) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1158400544433 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (58888916657 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082F00LogDown - (1 : Rat)) = N3.frac (58888916657) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1158400544433 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2257912172209 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082F00LogDown + (1 : Rat)) = N3.frac (2257912172209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58888916657 : Int) * 1099511627776 * (2257912172209 : Int) = (58888916657 : Int) * 1099511627776 * (2257912172209 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082F00LogDown - (1 : Rat)) / (q11EdgeS001G017082F00LogDown + (1 : Rat))) = N3.frac (58888916657) (2257912172209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082F00LogDown = ((q11EdgeS001G017082F00LogDown - (1 : Rat)) / (q11EdgeS001G017082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082F00LogDown = N3.frac (58888916657) (2257912172209) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt23 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58888916657 : Int) * 2257912172209 = (58888916657 : Int) * 2257912172209 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082F00LogDown = q11EdgeS001G017082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082F00LogH0 : Rat := ((11936367705060158800635358022704002909328330442116831298739878422169306832404361899829726950839223191499522913723461083434912748 : Rat) / 11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465)
def q11EdgeS001G017082F00LogH1 : Rat := ((780576808151870930506205350831244921655927298481911650882761825255009096596605483577262611474324615267 : Rat) / 2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265)
def q11EdgeS001G017082F00LogH2 : Rat := ((91872720556978521593070494870397164858400344457221274314170656211823705166688 : Rat) / 459140399619531142899465272426511007097375314875001598239101130919060024305065)
def q11EdgeS001G017082F00LogH3 : Rat := ((2574501864597409977639269062017064598923928437613615 : Rat) / 18011978251401602622192103404316205818803884550560373)
def q11EdgeS001G017082F00LogH4 : Rat := ((56111052292050529419837332 : Rat) / 504718570363546922322028419)
def q11EdgeS001G017082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082F00LogP1 : Rat := ((3467904505035092055649 : Rat) / 5098167377409564871939681)
def q11EdgeS001G017082F00LogP2 : Rat := ((12026361656042686820750987049859672512811201 : Rat) / 25991310608083120666943872156300441296975302381761)
def q11EdgeS001G017082F00LogP3 : Rat := ((41706273766171723850475325236438290450527988127820991330922524449 : Rat) / 132508051838248526089311766934058010706313222186147647399451985835226558241)
def q11EdgeS001G017082F00LogP4 : Rat := ((144633374681933796624594253725835678276182956228101285110885673895554822547471871062401 : Rat) / 675548227125854159808971507678568181955702902418980916565968015994229582133519537940380679385461121)
def q11EdgeS001G017082F00LogP5 : Rat := ((501574731637906637859225294759022693497498159318747726923591714477075083790872954464645766860088928643553249 : Rat) / 3444057933399896973929722085710205870245267038430959509154049373659968336001879333308135032905393686758803217483489882642401)
def q11EdgeS001G017082F00LogP6 : Rat := ((1739413271458863746596180616158390112448920125335761049005922060577917338317005634445745569719644492597328372095535105699002753601 : Rat) / 17558383801967958594095299826500135021097321993834820531690578133953277674829817826650910584315593922980287387314121048647256779774520361106565014081)
theorem q11EdgeS001G017082F00LogH6_exact : hsum (q11EdgeS001G017082F00LogY ^ 2) 6 0 = q11EdgeS001G017082F00LogH6 := by
  have hBridge1 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt2 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge6 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge8 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082F00LogH5_exact : hsum (q11EdgeS001G017082F00LogY ^ 2) 5 1 = q11EdgeS001G017082F00LogH5 := by
  have hBridge1 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt2 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge6 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge8 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3467904505035092055649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5098167377409564871939681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH6)) = q11EdgeS001G017082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F00LogY ^ 2) 5 0 q11EdgeS001G017082F00LogH6 q11EdgeS001G017082F00LogH5 q11EdgeS001G017082F00LogH6_exact hBridge32
theorem q11EdgeS001G017082F00LogH4_exact : hsum (q11EdgeS001G017082F00LogY ^ 2) 4 2 = q11EdgeS001G017082F00LogH4 := by
  have hBridge1 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt2 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge6 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge8 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F00LogH4 = N3.frac (56111052292050529419837332) (504718570363546922322028419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56079841151505213591336491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3467904505035092055649 : Int) * (1 : Int) * (56079841151505213591336491 : Int) = (3467904505035092055649 : Int) * 5098167377409564871939681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH5) = N3.frac (3467904505035092055649) (56079841151505213591336491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56079841151505213591336491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504718570363546922322028419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56079841151505213591336491 + (3467904505035092055649 : Int) * 9) * (504718570363546922322028419 : Int) = (56111052292050529419837332 : Int) * 9 * 56079841151505213591336491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH5)) = N3.frac (56111052292050529419837332) (504718570363546922322028419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504718570363546922322028419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504718570363546922322028419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56111052292050529419837332 : Int) * 504718570363546922322028419 = (56111052292050529419837332 : Int) * 504718570363546922322028419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH5)) = q11EdgeS001G017082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F00LogY ^ 2) 4 1 q11EdgeS001G017082F00LogH5 q11EdgeS001G017082F00LogH4 q11EdgeS001G017082F00LogH5_exact hBridge32
theorem q11EdgeS001G017082F00LogH3_exact : hsum (q11EdgeS001G017082F00LogY ^ 2) 3 3 = q11EdgeS001G017082F00LogH3 := by
  have hBridge1 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt2 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge6 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge8 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F00LogH3 = N3.frac (2574501864597409977639269062017064598923928437613615) (18011978251401602622192103404316205818803884550560373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F00LogH4 = N3.frac (56111052292050529419837332) (504718570363546922322028419) := rfl
  have hInt19 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504718570363546922322028419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2573139750200228946027443343473743688400554935794339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3467904505035092055649 : Int) * (56111052292050529419837332 : Int) * (2573139750200228946027443343473743688400554935794339 : Int) = (194587771025861658832245506188701503339071688468 : Int) * 5098167377409564871939681 * 504718570363546922322028419 := rfl
  have hBridge23 : ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH4) = N3.frac (194587771025861658832245506188701503339071688468) (2573139750200228946027443343473743688400554935794339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2573139750200228946027443343473743688400554935794339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18011978251401602622192103404316205818803884550560373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2573139750200228946027443343473743688400554935794339 + (194587771025861658832245506188701503339071688468 : Int) * 7) * (18011978251401602622192103404316205818803884550560373 : Int) = (2574501864597409977639269062017064598923928437613615 : Int) * 7 * 2573139750200228946027443343473743688400554935794339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH4)) = N3.frac (2574501864597409977639269062017064598923928437613615) (18011978251401602622192103404316205818803884550560373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18011978251401602622192103404316205818803884550560373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18011978251401602622192103404316205818803884550560373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2574501864597409977639269062017064598923928437613615 : Int) * 18011978251401602622192103404316205818803884550560373 = (2574501864597409977639269062017064598923928437613615 : Int) * 18011978251401602622192103404316205818803884550560373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH4)) = q11EdgeS001G017082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F00LogY ^ 2) 3 2 q11EdgeS001G017082F00LogH4 q11EdgeS001G017082F00LogH3 q11EdgeS001G017082F00LogH4_exact hBridge32
theorem q11EdgeS001G017082F00LogH2_exact : hsum (q11EdgeS001G017082F00LogY ^ 2) 2 4 = q11EdgeS001G017082F00LogH2 := by
  have hBridge1 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt2 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge6 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge8 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F00LogH2 = N3.frac (91872720556978521593070494870397164858400344457221274314170656211823705166688) (459140399619531142899465272426511007097375314875001598239101130919060024305065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F00LogH3 = N3.frac (2574501864597409977639269062017064598923928437613615) (18011978251401602622192103404316205818803884550560373) := rfl
  have hInt19 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18011978251401602622192103404316205818803884550560373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91828079923906228579893054485302201419475062975000319647820226183812004861013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3467904505035092055649 : Int) * (2574501864597409977639269062017064598923928437613615 : Int) * (91828079923906228579893054485302201419475062975000319647820226183812004861013 : Int) = (8928126614458602635488077018992687785056296444190933270086005602340061135 : Int) * 5098167377409564871939681 * 18011978251401602622192103404316205818803884550560373 := rfl
  have hBridge23 : ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH3) = N3.frac (8928126614458602635488077018992687785056296444190933270086005602340061135) (91828079923906228579893054485302201419475062975000319647820226183812004861013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91828079923906228579893054485302201419475062975000319647820226183812004861013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (459140399619531142899465272426511007097375314875001598239101130919060024305065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91828079923906228579893054485302201419475062975000319647820226183812004861013 + (8928126614458602635488077018992687785056296444190933270086005602340061135 : Int) * 5) * (459140399619531142899465272426511007097375314875001598239101130919060024305065 : Int) = (91872720556978521593070494870397164858400344457221274314170656211823705166688 : Int) * 5 * 91828079923906228579893054485302201419475062975000319647820226183812004861013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH3)) = N3.frac (91872720556978521593070494870397164858400344457221274314170656211823705166688) (459140399619531142899465272426511007097375314875001598239101130919060024305065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (459140399619531142899465272426511007097375314875001598239101130919060024305065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (459140399619531142899465272426511007097375314875001598239101130919060024305065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91872720556978521593070494870397164858400344457221274314170656211823705166688 : Int) * 459140399619531142899465272426511007097375314875001598239101130919060024305065 = (91872720556978521593070494870397164858400344457221274314170656211823705166688 : Int) * 459140399619531142899465272426511007097375314875001598239101130919060024305065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH3)) = q11EdgeS001G017082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F00LogY ^ 2) 2 3 q11EdgeS001G017082F00LogH3 q11EdgeS001G017082F00LogH2 q11EdgeS001G017082F00LogH3_exact hBridge32
theorem q11EdgeS001G017082F00LogH1_exact : hsum (q11EdgeS001G017082F00LogY ^ 2) 1 5 = q11EdgeS001G017082F00LogH1 := by
  have hBridge1 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt2 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge6 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge8 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F00LogH1 = N3.frac (780576808151870930506205350831244921655927298481911650882761825255009096596605483577262611474324615267) (2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F00LogH2 = N3.frac (91872720556978521593070494870397164858400344457221274314170656211823705166688) (459140399619531142899465272426511007097375314875001598239101130919060024305065) := rfl
  have hInt19 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (459140399619531142899465272426511007097375314875001598239101130919060024305065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3467904505035092055649 : Int) * (91872720556978521593070494870397164858400344457221274314170656211823705166688 : Int) * (2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265 : Int) = (318605821509375926843259462498671497090446187988692249068766781673929232390417256122926784117020512 : Int) * 5098167377409564871939681 * 459140399619531142899465272426511007097375314875001598239101130919060024305065 := rfl
  have hBridge23 : ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH2) = N3.frac (318605821509375926843259462498671497090446187988692249068766781673929232390417256122926784117020512) (2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265 + (318605821509375926843259462498671497090446187988692249068766781673929232390417256122926784117020512 : Int) * 3) * (2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265 : Int) = (780576808151870930506205350831244921655927298481911650882761825255009096596605483577262611474324615267 : Int) * 3 * 2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH2)) = N3.frac (780576808151870930506205350831244921655927298481911650882761825255009096596605483577262611474324615267) (2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (780576808151870930506205350831244921655927298481911650882761825255009096596605483577262611474324615267 : Int) * 2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265 = (780576808151870930506205350831244921655927298481911650882761825255009096596605483577262611474324615267 : Int) * 2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH2)) = q11EdgeS001G017082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F00LogY ^ 2) 1 4 q11EdgeS001G017082F00LogH2 q11EdgeS001G017082F00LogH1 q11EdgeS001G017082F00LogH2_exact hBridge32
theorem q11EdgeS001G017082F00LogH0_exact : hsum (q11EdgeS001G017082F00LogY ^ 2) 0 6 = q11EdgeS001G017082F00LogH0 := by
  have hBridge1 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt2 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge6 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge8 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F00LogH0 = N3.frac (11936367705060158800635358022704002909328330442116831298739878422169306832404361899829726950839223191499522913723461083434912748) (11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F00LogH1 = N3.frac (780576808151870930506205350831244921655927298481911650882761825255009096596605483577262611474324615267) (2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265) := rfl
  have hInt19 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3467904505035092055649 : Int) * (780576808151870930506205350831244921655927298481911650882761825255009096596605483577262611474324615267 : Int) * (11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465 : Int) = (2706965829515785968870995718139568928480153953556599521097342437516548157850009917039061822034066880269765143168640078993283 : Int) * 5098167377409564871939681 * 2340774606991084663738086274106238750476510556881768875901079175420005502092645198963419054070622784265 := rfl
  have hBridge23 : ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH1) = N3.frac (2706965829515785968870995718139568928480153953556599521097342437516548157850009917039061822034066880269765143168640078993283) (11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465 + (2706965829515785968870995718139568928480153953556599521097342437516548157850009917039061822034066880269765143168640078993283 : Int) * 1) * (11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465 : Int) = (11936367705060158800635358022704002909328330442116831298739878422169306832404361899829726950839223191499522913723461083434912748 : Int) * 1 * 11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH1)) = N3.frac (11936367705060158800635358022704002909328330442116831298739878422169306832404361899829726950839223191499522913723461083434912748) (11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11936367705060158800635358022704002909328330442116831298739878422169306832404361899829726950839223191499522913723461083434912748 : Int) * 11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465 = (11936367705060158800635358022704002909328330442116831298739878422169306832404361899829726950839223191499522913723461083434912748 : Int) * 11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082F00LogY ^ 2) * q11EdgeS001G017082F00LogH1)) = q11EdgeS001G017082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F00LogY ^ 2) 0 5 q11EdgeS001G017082F00LogH1 q11EdgeS001G017082F00LogH0 q11EdgeS001G017082F00LogH1_exact hBridge32
theorem q11EdgeS001G017082F00LogP0_exact : (q11EdgeS001G017082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082F00LogP0 := by
  have hBridge1 : q11EdgeS001G017082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082F00LogP1_exact : (q11EdgeS001G017082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082F00LogP1 := by
  have hBridge1 : q11EdgeS001G017082F00LogP1 = N3.frac (3467904505035092055649) (5098167377409564871939681) := rfl
  have hBridge2 : q11EdgeS001G017082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt4 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge8 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge10 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3467904505035092055649 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 1 * 5098167377409564871939681 := rfl
  have hBridge15 : (q11EdgeS001G017082F00LogP0 * (q11EdgeS001G017082F00LogY ^ 2)) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3467904505035092055649 : Int) * 5098167377409564871939681 = (3467904505035092055649 : Int) * 5098167377409564871939681 := rfl
  have hBridge19 : (q11EdgeS001G017082F00LogP0 * (q11EdgeS001G017082F00LogY ^ 2)) = q11EdgeS001G017082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F00LogY ^ 2) 0 q11EdgeS001G017082F00LogP0 q11EdgeS001G017082F00LogP1 q11EdgeS001G017082F00LogP0_exact hBridge19
theorem q11EdgeS001G017082F00LogP2_exact : (q11EdgeS001G017082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082F00LogP2 := by
  have hBridge1 : q11EdgeS001G017082F00LogP2 = N3.frac (12026361656042686820750987049859672512811201) (25991310608083120666943872156300441296975302381761) := rfl
  have hBridge2 : q11EdgeS001G017082F00LogP1 = N3.frac (3467904505035092055649) (5098167377409564871939681) := rfl
  have hBridge3 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt4 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge8 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge10 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge9.trans hBridge8
  have hInt11 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25991310608083120666943872156300441296975302381761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3467904505035092055649 : Int) * (3467904505035092055649 : Int) * (25991310608083120666943872156300441296975302381761 : Int) = (12026361656042686820750987049859672512811201 : Int) * 5098167377409564871939681 * 5098167377409564871939681 := rfl
  have hBridge15 : (q11EdgeS001G017082F00LogP1 * (q11EdgeS001G017082F00LogY ^ 2)) = N3.frac (12026361656042686820750987049859672512811201) (25991310608083120666943872156300441296975302381761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25991310608083120666943872156300441296975302381761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25991310608083120666943872156300441296975302381761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12026361656042686820750987049859672512811201 : Int) * 25991310608083120666943872156300441296975302381761 = (12026361656042686820750987049859672512811201 : Int) * 25991310608083120666943872156300441296975302381761 := rfl
  have hBridge19 : (q11EdgeS001G017082F00LogP1 * (q11EdgeS001G017082F00LogY ^ 2)) = q11EdgeS001G017082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F00LogY ^ 2) 1 q11EdgeS001G017082F00LogP1 q11EdgeS001G017082F00LogP2 q11EdgeS001G017082F00LogP1_exact hBridge19
theorem q11EdgeS001G017082F00LogP3_exact : (q11EdgeS001G017082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082F00LogP3 := by
  have hBridge1 : q11EdgeS001G017082F00LogP3 = N3.frac (41706273766171723850475325236438290450527988127820991330922524449) (132508051838248526089311766934058010706313222186147647399451985835226558241) := rfl
  have hBridge2 : q11EdgeS001G017082F00LogP2 = N3.frac (12026361656042686820750987049859672512811201) (25991310608083120666943872156300441296975302381761) := rfl
  have hBridge3 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt4 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge8 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge10 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge9.trans hBridge8
  have hInt11 : (25991310608083120666943872156300441296975302381761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132508051838248526089311766934058010706313222186147647399451985835226558241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12026361656042686820750987049859672512811201 : Int) * (3467904505035092055649 : Int) * (132508051838248526089311766934058010706313222186147647399451985835226558241 : Int) = (41706273766171723850475325236438290450527988127820991330922524449 : Int) * 25991310608083120666943872156300441296975302381761 * 5098167377409564871939681 := rfl
  have hBridge15 : (q11EdgeS001G017082F00LogP2 * (q11EdgeS001G017082F00LogY ^ 2)) = N3.frac (41706273766171723850475325236438290450527988127820991330922524449) (132508051838248526089311766934058010706313222186147647399451985835226558241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132508051838248526089311766934058010706313222186147647399451985835226558241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132508051838248526089311766934058010706313222186147647399451985835226558241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41706273766171723850475325236438290450527988127820991330922524449 : Int) * 132508051838248526089311766934058010706313222186147647399451985835226558241 = (41706273766171723850475325236438290450527988127820991330922524449 : Int) * 132508051838248526089311766934058010706313222186147647399451985835226558241 := rfl
  have hBridge19 : (q11EdgeS001G017082F00LogP2 * (q11EdgeS001G017082F00LogY ^ 2)) = q11EdgeS001G017082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F00LogY ^ 2) 2 q11EdgeS001G017082F00LogP2 q11EdgeS001G017082F00LogP3 q11EdgeS001G017082F00LogP2_exact hBridge19
theorem q11EdgeS001G017082F00LogP4_exact : (q11EdgeS001G017082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082F00LogP4 := by
  have hBridge1 : q11EdgeS001G017082F00LogP4 = N3.frac (144633374681933796624594253725835678276182956228101285110885673895554822547471871062401) (675548227125854159808971507678568181955702902418980916565968015994229582133519537940380679385461121) := rfl
  have hBridge2 : q11EdgeS001G017082F00LogP3 = N3.frac (41706273766171723850475325236438290450527988127820991330922524449) (132508051838248526089311766934058010706313222186147647399451985835226558241) := rfl
  have hBridge3 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt4 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge8 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge10 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge9.trans hBridge8
  have hInt11 : (132508051838248526089311766934058010706313222186147647399451985835226558241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (675548227125854159808971507678568181955702902418980916565968015994229582133519537940380679385461121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41706273766171723850475325236438290450527988127820991330922524449 : Int) * (3467904505035092055649 : Int) * (675548227125854159808971507678568181955702902418980916565968015994229582133519537940380679385461121 : Int) = (144633374681933796624594253725835678276182956228101285110885673895554822547471871062401 : Int) * 132508051838248526089311766934058010706313222186147647399451985835226558241 * 5098167377409564871939681 := rfl
  have hBridge15 : (q11EdgeS001G017082F00LogP3 * (q11EdgeS001G017082F00LogY ^ 2)) = N3.frac (144633374681933796624594253725835678276182956228101285110885673895554822547471871062401) (675548227125854159808971507678568181955702902418980916565968015994229582133519537940380679385461121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675548227125854159808971507678568181955702902418980916565968015994229582133519537940380679385461121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (675548227125854159808971507678568181955702902418980916565968015994229582133519537940380679385461121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144633374681933796624594253725835678276182956228101285110885673895554822547471871062401 : Int) * 675548227125854159808971507678568181955702902418980916565968015994229582133519537940380679385461121 = (144633374681933796624594253725835678276182956228101285110885673895554822547471871062401 : Int) * 675548227125854159808971507678568181955702902418980916565968015994229582133519537940380679385461121 := rfl
  have hBridge19 : (q11EdgeS001G017082F00LogP3 * (q11EdgeS001G017082F00LogY ^ 2)) = q11EdgeS001G017082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F00LogY ^ 2) 3 q11EdgeS001G017082F00LogP3 q11EdgeS001G017082F00LogP4 q11EdgeS001G017082F00LogP3_exact hBridge19
theorem q11EdgeS001G017082F00LogP5_exact : (q11EdgeS001G017082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082F00LogP5 := by
  have hBridge1 : q11EdgeS001G017082F00LogP5 = N3.frac (501574731637906637859225294759022693497498159318747726923591714477075083790872954464645766860088928643553249) (3444057933399896973929722085710205870245267038430959509154049373659968336001879333308135032905393686758803217483489882642401) := rfl
  have hBridge2 : q11EdgeS001G017082F00LogP4 = N3.frac (144633374681933796624594253725835678276182956228101285110885673895554822547471871062401) (675548227125854159808971507678568181955702902418980916565968015994229582133519537940380679385461121) := rfl
  have hBridge3 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt4 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge8 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge10 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge9.trans hBridge8
  have hInt11 : (675548227125854159808971507678568181955702902418980916565968015994229582133519537940380679385461121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3444057933399896973929722085710205870245267038430959509154049373659968336001879333308135032905393686758803217483489882642401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144633374681933796624594253725835678276182956228101285110885673895554822547471871062401 : Int) * (3467904505035092055649 : Int) * (3444057933399896973929722085710205870245267038430959509154049373659968336001879333308135032905393686758803217483489882642401 : Int) = (501574731637906637859225294759022693497498159318747726923591714477075083790872954464645766860088928643553249 : Int) * 675548227125854159808971507678568181955702902418980916565968015994229582133519537940380679385461121 * 5098167377409564871939681 := rfl
  have hBridge15 : (q11EdgeS001G017082F00LogP4 * (q11EdgeS001G017082F00LogY ^ 2)) = N3.frac (501574731637906637859225294759022693497498159318747726923591714477075083790872954464645766860088928643553249) (3444057933399896973929722085710205870245267038430959509154049373659968336001879333308135032905393686758803217483489882642401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3444057933399896973929722085710205870245267038430959509154049373659968336001879333308135032905393686758803217483489882642401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3444057933399896973929722085710205870245267038430959509154049373659968336001879333308135032905393686758803217483489882642401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (501574731637906637859225294759022693497498159318747726923591714477075083790872954464645766860088928643553249 : Int) * 3444057933399896973929722085710205870245267038430959509154049373659968336001879333308135032905393686758803217483489882642401 = (501574731637906637859225294759022693497498159318747726923591714477075083790872954464645766860088928643553249 : Int) * 3444057933399896973929722085710205870245267038430959509154049373659968336001879333308135032905393686758803217483489882642401 := rfl
  have hBridge19 : (q11EdgeS001G017082F00LogP4 * (q11EdgeS001G017082F00LogY ^ 2)) = q11EdgeS001G017082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F00LogY ^ 2) 4 q11EdgeS001G017082F00LogP4 q11EdgeS001G017082F00LogP5 q11EdgeS001G017082F00LogP4_exact hBridge19
theorem q11EdgeS001G017082F00LogP6_exact : (q11EdgeS001G017082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082F00LogP6 := by
  have hBridge1 : q11EdgeS001G017082F00LogP6 = N3.frac (1739413271458863746596180616158390112448920125335761049005922060577917338317005634445745569719644492597328372095535105699002753601) (17558383801967958594095299826500135021097321993834820531690578133953277674829817826650910584315593922980287387314121048647256779774520361106565014081) := rfl
  have hBridge2 : q11EdgeS001G017082F00LogP5 = N3.frac (501574731637906637859225294759022693497498159318747726923591714477075083790872954464645766860088928643553249) (3444057933399896973929722085710205870245267038430959509154049373659968336001879333308135032905393686758803217483489882642401) := rfl
  have hBridge3 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hInt4 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge8 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge10 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge9.trans hBridge8
  have hInt11 : (3444057933399896973929722085710205870245267038430959509154049373659968336001879333308135032905393686758803217483489882642401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17558383801967958594095299826500135021097321993834820531690578133953277674829817826650910584315593922980287387314121048647256779774520361106565014081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (501574731637906637859225294759022693497498159318747726923591714477075083790872954464645766860088928643553249 : Int) * (3467904505035092055649 : Int) * (17558383801967958594095299826500135021097321993834820531690578133953277674829817826650910584315593922980287387314121048647256779774520361106565014081 : Int) = (1739413271458863746596180616158390112448920125335761049005922060577917338317005634445745569719644492597328372095535105699002753601 : Int) * 3444057933399896973929722085710205870245267038430959509154049373659968336001879333308135032905393686758803217483489882642401 * 5098167377409564871939681 := rfl
  have hBridge15 : (q11EdgeS001G017082F00LogP5 * (q11EdgeS001G017082F00LogY ^ 2)) = N3.frac (1739413271458863746596180616158390112448920125335761049005922060577917338317005634445745569719644492597328372095535105699002753601) (17558383801967958594095299826500135021097321993834820531690578133953277674829817826650910584315593922980287387314121048647256779774520361106565014081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17558383801967958594095299826500135021097321993834820531690578133953277674829817826650910584315593922980287387314121048647256779774520361106565014081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17558383801967958594095299826500135021097321993834820531690578133953277674829817826650910584315593922980287387314121048647256779774520361106565014081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1739413271458863746596180616158390112448920125335761049005922060577917338317005634445745569719644492597328372095535105699002753601 : Int) * 17558383801967958594095299826500135021097321993834820531690578133953277674829817826650910584315593922980287387314121048647256779774520361106565014081 = (1739413271458863746596180616158390112448920125335761049005922060577917338317005634445745569719644492597328372095535105699002753601 : Int) * 17558383801967958594095299826500135021097321993834820531690578133953277674829817826650910584315593922980287387314121048647256779774520361106565014081 := rfl
  have hBridge19 : (q11EdgeS001G017082F00LogP5 * (q11EdgeS001G017082F00LogY ^ 2)) = q11EdgeS001G017082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F00LogY ^ 2) 5 q11EdgeS001G017082F00LogP5 q11EdgeS001G017082F00LogP6 q11EdgeS001G017082F00LogP5_exact hBridge19
def q11EdgeS001G017082F00LogPositive : QI := ⟨((585934047689 : Rat) / 274877906944), ((1171868095379 : Rat) / 549755813888)⟩
theorem q11EdgeS001G017082F00LogPositive_exact : logPos q11EdgeS001G017082F00LogArgument q11EdgeS001G017082F00LogK = q11EdgeS001G017082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082F00LogArgument q11EdgeS001G017082F00LogK q11EdgeS001G017082F00LogDown q11EdgeS001G017082F00LogUp q11EdgeS001G017082F00LogY q11EdgeS001G017082F00LogH0 q11EdgeS001G017082F00LogP6 q11EdgeS001G017082F00LogPositive
    q11EdgeS001G017082F00LogDown_exact q11EdgeS001G017082F00LogUp_exact q11EdgeS001G017082F00LogY_exact q11EdgeS001G017082F00LogH0_exact q11EdgeS001G017082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F00LogDown = N3.frac (1158400544433) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082F00LogUp = N3.frac (579200272217) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G017082F00LogY = N3.frac (58888916657) (2257912172209) := rfl
  have hBridge7 : q11EdgeS001G017082F00LogH0 = N3.frac (11936367705060158800635358022704002909328330442116831298739878422169306832404361899829726950839223191499522913723461083434912748) (11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465) := rfl
  have hBridge8 : q11EdgeS001G017082F00LogP6 = N3.frac (1739413271458863746596180616158390112448920125335761049005922060577917338317005634445745569719644492597328372095535105699002753601) (17558383801967958594095299826500135021097321993834820531690578133953277674829817826650910584315593922980287387314121048647256779774520361106565014081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1158400544433 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158400544432 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2257912172209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2257912172208 rfl
  have hInt15 : (0 : Int) * 2257912172209 ≤ (58888916657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58888916657 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G017082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58888916657 : Int) * (11936367705060158800635358022704002909328330442116831298739878422169306832404361899829726950839223191499522913723461083434912748 : Int) * (26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185 : Int) = (702919762970594048781800677246372341107721579254774041008421769525440971196921134842338972899037750730836955721522701287981500101038843436 : Int) * 2257912172209 * 11933660739230643014666487026985863340399850288163274699218781079731790284246511889912687889017189124619253148580292443355919465 := rfl
  have hBridge21 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogH0) = N3.frac (702919762970594048781800677246372341107721579254774041008421769525440971196921134842338972899037750730836955721522701287981500101038843436) (26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (702919762970594048781800677246372341107721579254774041008421769525440971196921134842338972899037750730836955721522701287981500101038843436 : Int) * (26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185 : Int) = (1405839525941188097563601354492744682215443158509548082016843539050881942393842269684677945798075501461673911443045402575963000202077686872 : Int) * 1 * 26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogH0)) = N3.frac (1405839525941188097563601354492744682215443158509548082016843539050881942393842269684677945798075501461673911443045402575963000202077686872) (26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17558383801967958594095299826500135021097321993834820531690578133953277674829817826650910584315593922980287387314121048647256779774520361106565014081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39645288510780793478211088152410060687517648345892290532651145597493482971290338733377108928979852120228380537777512367170696516629689605777223289874113381874929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58888916657 : Int) * (1739413271458863746596180616158390112448920125335761049005922060577917338317005634445745569719644492597328372095535105699002753601 : Int) * (39645288510780793478211088152410060687517648345892290532651145597493482971290338733377108928979852120228380537777512367170696516629689605777223289874113381874929 : Int) = (102432163175020743977221247739470342843297315430547626556576636924810679390785417452674919243447127380233123965195451281326258884822795631857 : Int) * 2257912172209 * 17558383801967958594095299826500135021097321993834820531690578133953277674829817826650910584315593922980287387314121048647256779774520361106565014081 := rfl
  have hBridge31 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogP6) = N3.frac (102432163175020743977221247739470342843297315430547626556576636924810679390785417452674919243447127380233123965195451281326258884822795631857) (39645288510780793478211088152410060687517648345892290532651145597493482971290338733377108928979852120228380537777512367170696516629689605777223289874113381874929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2257912172209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (58888916657 : Int) * (58888916657 : Int) * (5098167377409564871939681 : Int) = (3467904505035092055649 : Int) * 2257912172209 * 2257912172209 := rfl
  have hBridge36 : (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) = N3.frac (3467904505035092055649) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G017082F00LogY ^ 2) = (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogY) := pow_two q11EdgeS001G017082F00LogY
  have hBridge38 : (q11EdgeS001G017082F00LogY ^ 2) = N3.frac (3467904505035092055649) (5098167377409564871939681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5098167377409564871939681 - (3467904505035092055649 : Int) * 1) * (5098167377409564871939681 : Int) = (5094699472904529779884032 : Int) * 1 * 5098167377409564871939681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G017082F00LogY ^ 2)) = N3.frac (5094699472904529779884032) (5098167377409564871939681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39645288510780793478211088152410060687517648345892290532651145597493482971290338733377108928979852120228380537777512367170696516629689605777223289874113381874929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5098167377409564871939681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39618320766402849794101921001648304431668966248306899085031622351581629708891429716155808837342706777205440356340999639615670241747659335042122971268826569637888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5094699472904529779884032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (102432163175020743977221247739470342843297315430547626556576636924810679390785417452674919243447127380233123965195451281326258884822795631857 : Int) * 5098167377409564871939681 * (39618320766402849794101921001648304431668966248306899085031622351581629708891429716155808837342706777205440356340999639615670241747659335042122971268826569637888 : Int) = (102432163175020743977221247739470342843297315430547626556576636924810679390785417452674919243447127380233123965195451281326258884822795631857 : Int) * 39645288510780793478211088152410060687517648345892290532651145597493482971290338733377108928979852120228380537777512367170696516629689605777223289874113381874929 * (5094699472904529779884032 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogP6) / ((1 : Rat) - (q11EdgeS001G017082F00LogY ^ 2))) = N3.frac (102432163175020743977221247739470342843297315430547626556576636924810679390785417452674919243447127380233123965195451281326258884822795631857) (39618320766402849794101921001648304431668966248306899085031622351581629708891429716155808837342706777205440356340999639615670241747659335042122971268826569637888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39618320766402849794101921001648304431668966248306899085031622351581629708891429716155808837342706777205440356340999639615670241747659335042122971268826569637888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19809160383201424897050960500824152215834483124153449542515811175790814854445714858077904418671353388602720178170499819807835120873829667521061485634413284818944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (102432163175020743977221247739470342843297315430547626556576636924810679390785417452674919243447127380233123965195451281326258884822795631857 : Int) * (19809160383201424897050960500824152215834483124153449542515811175790814854445714858077904418671353388602720178170499819807835120873829667521061485634413284818944 : Int) = (102432163175020743977221247739470342843297315430547626556576636924810679390785417452674919243447127380233123965195451281326258884822795631857 : Int) * 1 * 39618320766402849794101921001648304431668966248306899085031622351581629708891429716155808837342706777205440356340999639615670241747659335042122971268826569637888 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogP6) / ((1 : Rat) - (q11EdgeS001G017082F00LogY ^ 2)))) = N3.frac (102432163175020743977221247739470342843297315430547626556576636924810679390785417452674919243447127380233123965195451281326258884822795631857) (19809160383201424897050960500824152215834483124153449542515811175790814854445714858077904418671353388602720178170499819807835120873829667521061485634413284818944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G017082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G017082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G017082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G017082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((579200272217 : Int) * 1099511627776 - (1158400544433 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G017082F00LogUp - q11EdgeS001G017082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1158400544433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1158400544433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1158400544433 : Int) = (1 : Int) * 1099511627776 * (1158400544433 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G017082F00LogUp - q11EdgeS001G017082F00LogDown) / q11EdgeS001G017082F00LogDown) = N3.frac (1) (1158400544433) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19809160383201424897050960500824152215834483124153449542515811175790814854445714858077904418671353388602720178170499819807835120873829667521061485634413284818944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1405839525941188097563601354492744682215443158509548082016843539050881942393842269684677945798075501461673911443045402575963000202077686872 : Int) * 19809160383201424897050960500824152215834483124153449542515811175790814854445714858077904418671353388602720178170499819807835120873829667521061485634413284818944 - (102432163175020743977221247739470342843297315430547626556576636924810679390785417452674919243447127380233123965195451281326258884822795631857 : Int) * 26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185) * (2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120 : Int) = (108520149875771591211393396682322008673340173336254053666178200301447374722847770820419613230703185519980008185608726357978492853061769149169163120514886806667559 : Int) * 26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185 * 19809160383201424897050960500824152215834483124153449542515811175790814854445714858077904418671353388602720178170499819807835120873829667521061485634413284818944 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogP6) / ((1 : Rat) - (q11EdgeS001G017082F00LogY ^ 2))))) = N3.frac (108520149875771591211393396682322008673340173336254053666178200301447374722847770820419613230703185519980008185608726357978492853061769149169163120514886806667559) (2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G017082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (198360618613829575938258252390531156793844292453395099827209489198497348758392339715784069438981257038429796095648048503858822602439128407450814818536128512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((108520149875771591211393396682322008673340173336254053666178200301447374722847770820419613230703185519980008185608726357978492853061769149169163120514886806667559 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120) * (198360618613829575938258252390531156793844292453395099827209489198497348758392339715784069438981257038429796095648048503858822602439128407450814818536128512000000000000000000000 : Int) = (422828598553815759394982621662592403601530690881754333474370805477079825859988860007754200012231074821913735871719577130536466694607519345735557377975053750040660173327681376887 : Int) * 2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogP6) / ((1 : Rat) - (q11EdgeS001G017082F00LogY ^ 2))))) + ((q11EdgeS001G017082F00LogK : Rat) * L2.lo)) = N3.frac (422828598553815759394982621662592403601530690881754333474370805477079825859988860007754200012231074821913735871719577130536466694607519345735557377975053750040660173327681376887) (198360618613829575938258252390531156793844292453395099827209489198497348758392339715784069438981257038429796095648048503858822602439128407450814818536128512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19809160383201424897050960500824152215834483124153449542515811175790814854445714858077904418671353388602720178170499819807835120873829667521061485634413284818944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1405839525941188097563601354492744682215443158509548082016843539050881942393842269684677945798075501461673911443045402575963000202077686872 : Int) * 19809160383201424897050960500824152215834483124153449542515811175790814854445714858077904418671353388602720178170499819807835120873829667521061485634413284818944 + (102432163175020743977221247739470342843297315430547626556576636924810679390785417452674919243447127380233123965195451281326258884822795631857 : Int) * 26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185) * (2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120 : Int) = (108520149875771591232904150949076364908556635361542825663270636541862376299728864574629855902768123185041741226732623107827448885752813918247677486327673889357529 : Int) * 26945157842121521872701439968776769096857446750765134176971849103066437023815483214184102986840648210508429076774190735226232208936615148185 * 19809160383201424897050960500824152215834483124153449542515811175790814854445714858077904418671353388602720178170499819807835120873829667521061485634413284818944 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogP6) / ((1 : Rat) - (q11EdgeS001G017082F00LogY ^ 2))))) = N3.frac (108520149875771591232904150949076364908556635361542825663270636541862376299728864574629855902768123185041741226732623107827448885752813918247677486327673889357529) (2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1158400544433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((108520149875771591232904150949076364908556635361542825663270636541862376299728864574629855902768123185041741226732623107827448885752813918247677486327673889357529 : Int) * 1158400544433 + (1 : Int) * 2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120) * (2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120 : Int) = (108520149877567137557732774350982810249073537907316148371341001078370822836810150863425489528652945459393473628033174887389427026993643784893935538181525331902169 : Int) * 2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120 * 1158400544433 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogP6) / ((1 : Rat) - (q11EdgeS001G017082F00LogY ^ 2))))) + ((q11EdgeS001G017082F00LogUp - q11EdgeS001G017082F00LogDown) / q11EdgeS001G017082F00LogDown)) = N3.frac (108520149877567137557732774350982810249073537907316148371341001078370822836810150863425489528652945459393473628033174887389427026993643784893935538181525331902169) (2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G017082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (198360618613829575938258252390531156793844292453395099827209489198497348758392339715784069438981257038429796095648048503858822602439128407450814818536128512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((108520149877567137557732774350982810249073537907316148371341001078370822836810150863425489528652945459393473628033174887389427026993643784893935538181525331902169 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120) * (198360618613829575938258252390531156793844292453395099827209489198497348758392339715784069438981257038429796095648048503858822602439128407450814818536128512000000000000000000000 : Int) = (422828598553986996039019798098956506005009734568508722536599071521794923737477459838703981713996150516923730887274570268546567157526333249445373402826079795887956350998621793673 : Int) * 2079961840236149614190350852586535982662620728036112201964160173458035559716800060098179963960492105803285618707902481079822687691752115089711455991613394905989120 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogP6) / ((1 : Rat) - (q11EdgeS001G017082F00LogY ^ 2))))) + ((q11EdgeS001G017082F00LogUp - q11EdgeS001G017082F00LogDown) / q11EdgeS001G017082F00LogDown)) + ((q11EdgeS001G017082F00LogK : Rat) * L2.hi)) = N3.frac (422828598553986996039019798098956506005009734568508722536599071521794923737477459838703981713996150516923730887274570268546567157526333249445373402826079795887956350998621793673) (198360618613829575938258252390531156793844292453395099827209489198497348758392339715784069438981257038429796095648048503858822602439128407450814818536128512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (198360618613829575938258252390531156793844292453395099827209489198497348758392339715784069438981257038429796095648048503858822602439128407450814818536128512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2343736190756 : Int) * 198360618613829575938258252390531156793844292453395099827209489198497348758392339715784069438981257038429796095648048503858822602439128407450814818536128512000000000000000000000 ≤ (422828598553815759394982621662592403601530690881754333474370805477079825859988860007754200012231074821913735871719577130536466694607519345735557377975053750040660173327681376887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170165857474676168303808824392582832507319008487047892213591852247282064350361842802742838362456839023755945323331878471686469235591805475774620549736858289173249340906313613312 rfl
  have hInt114 : (422828598553815759394982621662592403601530690881754333474370805477079825859988860007754200012231074821913735871719577130536466694607519345735557377975053750040660173327681376887 : Int) * 1099511627776 < ((2343736190756 : Int)+1) * 198360618613829575938258252390531156793844292453395099827209489198497348758392339715784069438981257038429796095648048503858822602439128407450814818536128512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28194761139153407634449427997948324286525283966347207613617636951215284408030496913041231076524418014673850772316170032172353366847322931676194268799270222826750659093686386687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogP6) / ((1 : Rat) - (q11EdgeS001G017082F00LogY ^ 2))))) + ((q11EdgeS001G017082F00LogK : Rat) * L2.lo))) = N3.frac (2343736190756) 1099511627776 := root129_rdn_cert (2343736190756 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (198360618613829575938258252390531156793844292453395099827209489198497348758392339715784069438981257038429796095648048503858822602439128407450814818536128512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2343736190758 : Int)-1) * 198360618613829575938258252390531156793844292453395099827209489198497348758392339715784069438981257038429796095648048503858822602439128407450814818536128512000000000000000000000 < (422828598553986996039019798098956506005009734568508722536599071521794923737477459838703981713996150516923730887274570268546567157526333249445373402826079795887956350998621793673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160081920081061940171155684664448925240609284156663748889068832489437742602642406106536518691769722127843094445679607480983850036353419701765121304534155216531851493989047861247 rfl
  have hInt118 : (422828598553986996039019798098956506005009734568508722536599071521794923737477459838703981713996150516923730887274570268546567157526333249445373402826079795887956350998621793673 : Int) * 1099511627776 ≤ (2343736190758 : Int) * 198360618613829575938258252390531156793844292453395099827209489198497348758392339715784069438981257038429796095648048503858822602439128407450814818536128512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38278698532767635767102567726082231553235008296731350938140656709059606155749933609247550747211534910586701649968441022874972566085708705685693514001973295468148506010952138752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogP6) / ((1 : Rat) - (q11EdgeS001G017082F00LogY ^ 2))))) + ((q11EdgeS001G017082F00LogUp - q11EdgeS001G017082F00LogDown) / q11EdgeS001G017082F00LogDown)) + ((q11EdgeS001G017082F00LogK : Rat) * L2.hi))) = N3.frac (2343736190758) 1099511627776 := root129_rup_cert (2343736190758 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G017082F00LogPositive.lo = N3.frac (585934047689) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G017082F00LogPositive.hi = N3.frac (1171868095379) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2343736190756 : Int) * 274877906944 = (585934047689 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogP6) / ((1 : Rat) - (q11EdgeS001G017082F00LogY ^ 2))))) + ((q11EdgeS001G017082F00LogK : Rat) * L2.lo))) = q11EdgeS001G017082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2343736190758 : Int) * 549755813888 = (1171868095379 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082F00LogY * q11EdgeS001G017082F00LogP6) / ((1 : Rat) - (q11EdgeS001G017082F00LogY ^ 2))))) + ((q11EdgeS001G017082F00LogUp - q11EdgeS001G017082F00LogDown) / q11EdgeS001G017082F00LogDown)) + ((q11EdgeS001G017082F00LogK : Rat) * L2.hi))) = q11EdgeS001G017082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G017082F00LogValue : QI := ⟨((585934047689 : Rat) / 274877906944), ((1171868095379 : Rat) / 549755813888)⟩
theorem q11EdgeS001G017082F00LogValue_exact : logI q11EdgeS001G017082F00LogArgument = q11EdgeS001G017082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082F00LogArgument q11EdgeS001G017082F00LogK q11EdgeS001G017082F00LogPositive q11EdgeS001G017082F00LogValue q11EdgeS001G017082F00LogK_exact q11EdgeS001G017082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F00LogArgument = N3.frac (13220834752922258578511932417029669118238521) (1568591884041326121709456102087488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt7 : (0 : Int) * 1568591884041326121709456102087488025000000 < (13220834752922258578511932417029669118238521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13220834752922258578511932417029669118238520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082F00LogPositive.lo = N3.frac (585934047689) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G017082F00LogPositive.hi = N3.frac (1171868095379) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G017082F00LogValue.lo = N3.frac (585934047689) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G017082F00LogValue.hi = N3.frac (1171868095379) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (585934047689 : Int) * 274877906944 = (585934047689 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G017082F00LogPositive.lo = q11EdgeS001G017082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1171868095379 : Int) * 549755813888 = (1171868095379 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G017082F00LogPositive.hi = q11EdgeS001G017082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082F00AtanMagnitude : Rat := ((519121649602598581827 : Rat) / 18046247675000000000)
def q11EdgeS001G017082F00AtanReduced : Rat := ((18046247675000000000 : Rat) / 519121649602598581827)
def q11EdgeS001G017082F00AtanRatio : Rat := ((18046247675000000000 : Rat) / 519121649602598581827)
def q11EdgeS001G017082F00AtanDown : Rat := ((38222368825 : Rat) / 1099511627776)
def q11EdgeS001G017082F00AtanUp : Rat := ((19111184413 : Rat) / 549755813888)
def q11EdgeS001G017082F00AtanIndex : Nat := 0
theorem q11EdgeS001G017082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082F00AtanArgument = q11EdgeS001G017082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082F00AtanArgument = N3.frac (519121649602598581827) (18046247675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18046247675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18046247674999999999 rfl
  have hInt5 : (0 : Int) * 18046247675000000000 ≤ (519121649602598581827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 519121649602598581827 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082F00AtanMagnitude = N3.frac (519121649602598581827) (18046247675000000000) := rfl
  have hInt8 : (18046247675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18046247675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (519121649602598581827 : Int) * 18046247675000000000 = (519121649602598581827 : Int) * 18046247675000000000 := rfl
  have hBridge11 : q11EdgeS001G017082F00AtanArgument = q11EdgeS001G017082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082F00AtanMagnitude = q11EdgeS001G017082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G017082F00AtanMagnitude = N3.frac (519121649602598581827) (18046247675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18046247675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18046247674999999999 rfl
  have hInt5 : (1 : Int) * 18046247675000000000 < (519121649602598581827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501075401927598581826 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (18046247675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (519121649602598581827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (519121649602598581827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 18046247675000000000 * (519121649602598581827 : Int) = (18046247675000000000 : Int) * 1 * (519121649602598581827 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082F00AtanMagnitude) = N3.frac (18046247675000000000) (519121649602598581827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082F00AtanReduced = N3.frac (18046247675000000000) (519121649602598581827) := rfl
  have hInt14 : (519121649602598581827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (519121649602598581827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (18046247675000000000 : Int) * 519121649602598581827 = (18046247675000000000 : Int) * 519121649602598581827 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082F00AtanMagnitude) = q11EdgeS001G017082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082F00AtanIndex_exact : atIdx q11EdgeS001G017082F00AtanReduced = q11EdgeS001G017082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G017082F00AtanReduced = N3.frac (18046247675000000000) (519121649602598581827) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (519121649602598581827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519121649602598581826 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (18046247675000000000 : Int) * 8 < (1 : Int) * 519121649602598581827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374751668202598581826 rfl
  have hBridge13 : q11EdgeS001G017082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082F00AtanIndex]
theorem q11EdgeS001G017082F00AtanRatio_exact : (q11EdgeS001G017082F00AtanReduced - (q11EdgeS001G017082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082F00AtanReduced * ((q11EdgeS001G017082F00AtanIndex : Rat) / 4)) = q11EdgeS001G017082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G017082F00AtanReduced = N3.frac (18046247675000000000) (519121649602598581827) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (519121649602598581827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (519121649602598581827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((18046247675000000000 : Int) * 1 - (0 : Int) * 519121649602598581827) * (519121649602598581827 : Int) = (18046247675000000000 : Int) * 519121649602598581827 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082F00AtanReduced - ((q11EdgeS001G017082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (18046247675000000000) (519121649602598581827) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (519121649602598581827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18046247675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 519121649602598581827 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082F00AtanReduced * ((q11EdgeS001G017082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082F00AtanReduced * ((q11EdgeS001G017082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (519121649602598581827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519121649602598581827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (18046247675000000000 : Int) * 1 * (519121649602598581827 : Int) = (18046247675000000000 : Int) * 519121649602598581827 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082F00AtanReduced - ((q11EdgeS001G017082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082F00AtanReduced * ((q11EdgeS001G017082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18046247675000000000) (519121649602598581827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082F00AtanRatio = N3.frac (18046247675000000000) (519121649602598581827) := rfl
  have hInt35 : (519121649602598581827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (519121649602598581827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (18046247675000000000 : Int) * 519121649602598581827 = (18046247675000000000 : Int) * 519121649602598581827 := rfl
  have hBridge38 : ((q11EdgeS001G017082F00AtanReduced - ((q11EdgeS001G017082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082F00AtanReduced * ((q11EdgeS001G017082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082F00AtanDown_exact : rdn q11EdgeS001G017082F00AtanRatio = q11EdgeS001G017082F00AtanDown := by
  have hBridge1 : q11EdgeS001G017082F00AtanRatio = N3.frac (18046247675000000000) (519121649602598581827) := rfl
  have hInt2 : 0 < (519121649602598581827 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38222368825 : Int) * 519121649602598581827 ≤ (18046247675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235167747786463656725 rfl
  have hInt4 : (18046247675000000000 : Int) * 1099511627776 < ((38222368825 : Int)+1) * 519121649602598581827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283953901816134925101 rfl
  have hBridge5 : (rdn q11EdgeS001G017082F00AtanRatio) = N3.frac (38222368825) 1099511627776 := root129_rdn_cert (38222368825 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38222368825 : Int) * 1099511627776 = (38222368825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082F00AtanRatio) = q11EdgeS001G017082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082F00AtanUp_exact : rup q11EdgeS001G017082F00AtanRatio = q11EdgeS001G017082F00AtanUp := by
  have hBridge1 : q11EdgeS001G017082F00AtanRatio = N3.frac (18046247675000000000) (519121649602598581827) := rfl
  have hInt2 : 0 < (519121649602598581827 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38222368826 : Int)-1) * 519121649602598581827 < (18046247675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235167747786463656724 rfl
  have hInt4 : (18046247675000000000 : Int) * 1099511627776 ≤ (38222368826 : Int) * 519121649602598581827 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283953901816134925102 rfl
  have hBridge5 : (rup q11EdgeS001G017082F00AtanRatio) = N3.frac (38222368826) 1099511627776 := root129_rup_cert (38222368826 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082F00AtanUp = N3.frac (19111184413) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38222368826 : Int) * 549755813888 = (19111184413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082F00AtanRatio) = q11EdgeS001G017082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082F00AtanH0 : Rat := ((1788778836266691741699922795523922482463498837255480714219043623535185693441013089911277932082412582503887838319476131110193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G017082F00AtanH1 : Rat := ((493055549209671095700144820079517510176738138582792127580497913723712190217542282730510758950594431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G017082F00AtanH2 : Rat := ((1223369094197095439239622851235411450171012495613154291407569032720707407893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G017082F00AtanH3 : Rat := ((144552800736253724448967423647829188485321163883999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G017082F00AtanH4 : Rat := ((13285035470453571934842311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G017082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082F00AtanP1 : Rat := ((1460949478594331880625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G017082F00AtanP2 : Rat := ((2134373379005050185868934511827249250390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G017082F00AtanP3 : Rat := ((3118211675183050372709030219810194266713330241949031672119140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G017082F00AtanP4 : Rat := ((4555549721005435605555337114654193679493182481699377924442179908990600976715087890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G017082F00AtanP5 : Rat := ((6655427989613445216064538267065109611424752427273622372853222106948235943223173032472754864597320556640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G017082F00AtanP6 : Rat := ((9723244051247885243622306257628842968460859989584467664565601734078015916186102226956797421124732740173533287107944488525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G017082F00AtanH6_exact : hsum (-q11EdgeS001G017082F00AtanDown ^ 2) 6 0 = q11EdgeS001G017082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38222368825 : Int) * (38222368825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00AtanDown ^ 2) = (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) := pow_two q11EdgeS001G017082F00AtanDown
  have hBridge8 : (q11EdgeS001G017082F00AtanDown ^ 2) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F00AtanDown ^ 2)) = N3.frac (-1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082F00AtanH5_exact : hsum (-q11EdgeS001G017082F00AtanDown ^ 2) 5 1 = q11EdgeS001G017082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38222368825 : Int) * (38222368825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00AtanDown ^ 2) = (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) := pow_two q11EdgeS001G017082F00AtanDown
  have hBridge8 : (q11EdgeS001G017082F00AtanDown ^ 2) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F00AtanDown ^ 2)) = N3.frac (-1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1460949478594331880625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH6)) = q11EdgeS001G017082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F00AtanDown ^ 2) 5 0 q11EdgeS001G017082F00AtanH6 q11EdgeS001G017082F00AtanH5 q11EdgeS001G017082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_abc16fa5dc088f13 : q11EdgeS001G017082F00AtanH4 = N3.frac (13285035470453571934842311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanH4_exact : hsum (-q11EdgeS001G017082F00AtanDown ^ 2) 4 2 = q11EdgeS001G017082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38222368825 : Int) * (38222368825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00AtanDown ^ 2) = (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) := pow_two q11EdgeS001G017082F00AtanDown
  have hBridge8 : (q11EdgeS001G017082F00AtanDown ^ 2) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F00AtanDown ^ 2)) = N3.frac (-1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F00AtanH4 = N3.frac (13285035470453571934842311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_abc16fa5dc088f13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1460949478594331880625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1460949478594331880625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH5) = N3.frac (-1460949478594331880625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1460949478594331880625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285035470453571934842311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH5)) = N3.frac (13285035470453571934842311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285035470453571934842311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285035470453571934842311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH5)) = q11EdgeS001G017082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F00AtanDown ^ 2) 4 1 q11EdgeS001G017082F00AtanH5 q11EdgeS001G017082F00AtanH4 q11EdgeS001G017082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_14a2edf968dd3b1b : q11EdgeS001G017082F00AtanH3 = N3.frac (144552800736253724448967423647829188485321163883999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanH3_exact : hsum (-q11EdgeS001G017082F00AtanDown ^ 2) 3 3 = q11EdgeS001G017082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38222368825 : Int) * (38222368825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00AtanDown ^ 2) = (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) := pow_two q11EdgeS001G017082F00AtanDown
  have hBridge8 : (q11EdgeS001G017082F00AtanDown ^ 2) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F00AtanDown ^ 2)) = N3.frac (-1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F00AtanH3 = N3.frac (144552800736253724448967423647829188485321163883999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14a2edf968dd3b1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F00AtanH4 = N3.frac (13285035470453571934842311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_abc16fa5dc088f13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1460949478594331880625 : Int) * (13285035470453571934842311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-19408765643666350456767827297547208659451124375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH4) = N3.frac (-19408765643666350456767827297547208659451124375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-19408765643666350456767827297547208659451124375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144552800736253724448967423647829188485321163883999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH4)) = N3.frac (144552800736253724448967423647829188485321163883999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144552800736253724448967423647829188485321163883999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144552800736253724448967423647829188485321163883999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH4)) = q11EdgeS001G017082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F00AtanDown ^ 2) 3 2 q11EdgeS001G017082F00AtanH4 q11EdgeS001G017082F00AtanH3 q11EdgeS001G017082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ffac2b412a07aae0 : q11EdgeS001G017082F00AtanH2 = N3.frac (1223369094197095439239622851235411450171012495613154291407569032720707407893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanH2_exact : hsum (-q11EdgeS001G017082F00AtanDown ^ 2) 2 4 = q11EdgeS001G017082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38222368825 : Int) * (38222368825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00AtanDown ^ 2) = (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) := pow_two q11EdgeS001G017082F00AtanDown
  have hBridge8 : (q11EdgeS001G017082F00AtanDown ^ 2) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F00AtanDown ^ 2)) = N3.frac (-1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F00AtanH2 = N3.frac (1223369094197095439239622851235411450171012495613154291407569032720707407893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffac2b412a07aae0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F00AtanH3 = N3.frac (144552800736253724448967423647829188485321163883999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14a2edf968dd3b1b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1460949478594331880625 : Int) * (144552800736253724448967423647829188485321163883999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-211184338864980232320463355886216259486768984329929314140812955015619375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH3) = N3.frac (-211184338864980232320463355886216259486768984329929314140812955015619375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-211184338864980232320463355886216259486768984329929314140812955015619375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223369094197095439239622851235411450171012495613154291407569032720707407893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH3)) = N3.frac (1223369094197095439239622851235411450171012495613154291407569032720707407893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223369094197095439239622851235411450171012495613154291407569032720707407893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223369094197095439239622851235411450171012495613154291407569032720707407893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH3)) = q11EdgeS001G017082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F00AtanDown ^ 2) 2 3 q11EdgeS001G017082F00AtanH3 q11EdgeS001G017082F00AtanH2 q11EdgeS001G017082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5e34858f02dea0e7 : q11EdgeS001G017082F00AtanH1 = N3.frac (493055549209671095700144820079517510176738138582792127580497913723712190217542282730510758950594431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanH1_exact : hsum (-q11EdgeS001G017082F00AtanDown ^ 2) 1 5 = q11EdgeS001G017082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38222368825 : Int) * (38222368825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00AtanDown ^ 2) = (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) := pow_two q11EdgeS001G017082F00AtanDown
  have hBridge8 : (q11EdgeS001G017082F00AtanDown ^ 2) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F00AtanDown ^ 2)) = N3.frac (-1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F00AtanH1 = N3.frac (493055549209671095700144820079517510176738138582792127580497913723712190217542282730510758950594431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5e34858f02dea0e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F00AtanH2 = N3.frac (1223369094197095439239622851235411450171012495613154291407569032720707407893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffac2b412a07aae0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1460949478594331880625 : Int) * (1223369094197095439239622851235411450171012495613154291407569032720707407893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-357456088059133333105194045649028296486606081594662277268697683220566437785684324793483131754625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH2) = N3.frac (-357456088059133333105194045649028296486606081594662277268697683220566437785684324793483131754625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-357456088059133333105194045649028296486606081594662277268697683220566437785684324793483131754625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493055549209671095700144820079517510176738138582792127580497913723712190217542282730510758950594431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH2)) = N3.frac (493055549209671095700144820079517510176738138582792127580497913723712190217542282730510758950594431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493055549209671095700144820079517510176738138582792127580497913723712190217542282730510758950594431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493055549209671095700144820079517510176738138582792127580497913723712190217542282730510758950594431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH2)) = q11EdgeS001G017082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F00AtanDown ^ 2) 1 4 q11EdgeS001G017082F00AtanH2 q11EdgeS001G017082F00AtanH1 q11EdgeS001G017082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a457363782f1d995 : q11EdgeS001G017082F00AtanH0 = N3.frac (1788778836266691741699922795523922482463498837255480714219043623535185693441013089911277932082412582503887838319476131110193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanH0_exact : hsum (-q11EdgeS001G017082F00AtanDown ^ 2) 0 6 = q11EdgeS001G017082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38222368825 : Int) * (38222368825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F00AtanDown ^ 2) = (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) := pow_two q11EdgeS001G017082F00AtanDown
  have hBridge8 : (q11EdgeS001G017082F00AtanDown ^ 2) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F00AtanDown ^ 2)) = N3.frac (-1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F00AtanH0 = N3.frac (1788778836266691741699922795523922482463498837255480714219043623535185693441013089911277932082412582503887838319476131110193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a457363782f1d995
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F00AtanH1 = N3.frac (493055549209671095700144820079517510176738138582792127580497913723712190217542282730510758950594431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5e34858f02dea0e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1460949478594331880625 : Int) * (493055549209671095700144820079517510176738138582792127580497913723712190217542282730510758950594431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-720329247535910931629190674164746446987277175171180172603310547483108616657857967066297740722934681193059857637881799375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH1) = N3.frac (-720329247535910931629190674164746446987277175171180172603310547483108616657857967066297740722934681193059857637881799375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-720329247535910931629190674164746446987277175171180172603310547483108616657857967066297740722934681193059857637881799375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788778836266691741699922795523922482463498837255480714219043623535185693441013089911277932082412582503887838319476131110193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH1)) = N3.frac (1788778836266691741699922795523922482463498837255480714219043623535185693441013089911277932082412582503887838319476131110193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788778836266691741699922795523922482463498837255480714219043623535185693441013089911277932082412582503887838319476131110193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788778836266691741699922795523922482463498837255480714219043623535185693441013089911277932082412582503887838319476131110193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082F00AtanDown ^ 2)) * q11EdgeS001G017082F00AtanH1)) = q11EdgeS001G017082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F00AtanDown ^ 2) 0 5 q11EdgeS001G017082F00AtanH1 q11EdgeS001G017082F00AtanH0 q11EdgeS001G017082F00AtanH1_exact hBridge33
theorem q11EdgeS001G017082F00AtanP0_exact : (q11EdgeS001G017082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G017082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_22a31e58cc89f99a : q11EdgeS001G017082F00AtanP1 = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanP1_exact : (q11EdgeS001G017082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G017082F00AtanP1 = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22a31e58cc89f99a
  have hBridge2 : q11EdgeS001G017082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38222368825 : Int) * (38222368825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F00AtanDown ^ 2) = (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) := pow_two q11EdgeS001G017082F00AtanDown
  have hBridge10 : (q11EdgeS001G017082F00AtanDown ^ 2) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1460949478594331880625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F00AtanP0 * (q11EdgeS001G017082F00AtanDown ^ 2)) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1460949478594331880625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1460949478594331880625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F00AtanP0 * (q11EdgeS001G017082F00AtanDown ^ 2)) = q11EdgeS001G017082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F00AtanDown ^ 2) 0 q11EdgeS001G017082F00AtanP0 q11EdgeS001G017082F00AtanP1 q11EdgeS001G017082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_952325f7c22a938c : q11EdgeS001G017082F00AtanP2 = N3.frac (2134373379005050185868934511827249250390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanP2_exact : (q11EdgeS001G017082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G017082F00AtanP2 = N3.frac (2134373379005050185868934511827249250390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_952325f7c22a938c
  have hBridge2 : q11EdgeS001G017082F00AtanP1 = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22a31e58cc89f99a
  have hBridge3 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38222368825 : Int) * (38222368825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F00AtanDown ^ 2) = (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) := pow_two q11EdgeS001G017082F00AtanDown
  have hBridge10 : (q11EdgeS001G017082F00AtanDown ^ 2) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1460949478594331880625 : Int) * (1460949478594331880625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2134373379005050185868934511827249250390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F00AtanP1 * (q11EdgeS001G017082F00AtanDown ^ 2)) = N3.frac (2134373379005050185868934511827249250390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2134373379005050185868934511827249250390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2134373379005050185868934511827249250390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F00AtanP1 * (q11EdgeS001G017082F00AtanDown ^ 2)) = q11EdgeS001G017082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F00AtanDown ^ 2) 1 q11EdgeS001G017082F00AtanP1 q11EdgeS001G017082F00AtanP2 q11EdgeS001G017082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d3edff41ebd063b4 : q11EdgeS001G017082F00AtanP3 = N3.frac (3118211675183050372709030219810194266713330241949031672119140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanP3_exact : (q11EdgeS001G017082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G017082F00AtanP3 = N3.frac (3118211675183050372709030219810194266713330241949031672119140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3edff41ebd063b4
  have hBridge2 : q11EdgeS001G017082F00AtanP2 = N3.frac (2134373379005050185868934511827249250390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_952325f7c22a938c
  have hBridge3 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38222368825 : Int) * (38222368825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F00AtanDown ^ 2) = (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) := pow_two q11EdgeS001G017082F00AtanDown
  have hBridge10 : (q11EdgeS001G017082F00AtanDown ^ 2) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2134373379005050185868934511827249250390625 : Int) * (1460949478594331880625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3118211675183050372709030219810194266713330241949031672119140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F00AtanP2 * (q11EdgeS001G017082F00AtanDown ^ 2)) = N3.frac (3118211675183050372709030219810194266713330241949031672119140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3118211675183050372709030219810194266713330241949031672119140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3118211675183050372709030219810194266713330241949031672119140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F00AtanP2 * (q11EdgeS001G017082F00AtanDown ^ 2)) = q11EdgeS001G017082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F00AtanDown ^ 2) 2 q11EdgeS001G017082F00AtanP2 q11EdgeS001G017082F00AtanP3 q11EdgeS001G017082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4cbf090d72b73afc : q11EdgeS001G017082F00AtanP4 = N3.frac (4555549721005435605555337114654193679493182481699377924442179908990600976715087890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanP4_exact : (q11EdgeS001G017082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G017082F00AtanP4 = N3.frac (4555549721005435605555337114654193679493182481699377924442179908990600976715087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4cbf090d72b73afc
  have hBridge2 : q11EdgeS001G017082F00AtanP3 = N3.frac (3118211675183050372709030219810194266713330241949031672119140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3edff41ebd063b4
  have hBridge3 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38222368825 : Int) * (38222368825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F00AtanDown ^ 2) = (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) := pow_two q11EdgeS001G017082F00AtanDown
  have hBridge10 : (q11EdgeS001G017082F00AtanDown ^ 2) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3118211675183050372709030219810194266713330241949031672119140625 : Int) * (1460949478594331880625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4555549721005435605555337114654193679493182481699377924442179908990600976715087890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F00AtanP3 * (q11EdgeS001G017082F00AtanDown ^ 2)) = N3.frac (4555549721005435605555337114654193679493182481699377924442179908990600976715087890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4555549721005435605555337114654193679493182481699377924442179908990600976715087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4555549721005435605555337114654193679493182481699377924442179908990600976715087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F00AtanP3 * (q11EdgeS001G017082F00AtanDown ^ 2)) = q11EdgeS001G017082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F00AtanDown ^ 2) 3 q11EdgeS001G017082F00AtanP3 q11EdgeS001G017082F00AtanP4 q11EdgeS001G017082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1ced7cef5d26ae5 : q11EdgeS001G017082F00AtanP5 = N3.frac (6655427989613445216064538267065109611424752427273622372853222106948235943223173032472754864597320556640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanP5_exact : (q11EdgeS001G017082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G017082F00AtanP5 = N3.frac (6655427989613445216064538267065109611424752427273622372853222106948235943223173032472754864597320556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1ced7cef5d26ae5
  have hBridge2 : q11EdgeS001G017082F00AtanP4 = N3.frac (4555549721005435605555337114654193679493182481699377924442179908990600976715087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4cbf090d72b73afc
  have hBridge3 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38222368825 : Int) * (38222368825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F00AtanDown ^ 2) = (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) := pow_two q11EdgeS001G017082F00AtanDown
  have hBridge10 : (q11EdgeS001G017082F00AtanDown ^ 2) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4555549721005435605555337114654193679493182481699377924442179908990600976715087890625 : Int) * (1460949478594331880625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6655427989613445216064538267065109611424752427273622372853222106948235943223173032472754864597320556640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F00AtanP4 * (q11EdgeS001G017082F00AtanDown ^ 2)) = N3.frac (6655427989613445216064538267065109611424752427273622372853222106948235943223173032472754864597320556640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6655427989613445216064538267065109611424752427273622372853222106948235943223173032472754864597320556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6655427989613445216064538267065109611424752427273622372853222106948235943223173032472754864597320556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F00AtanP4 * (q11EdgeS001G017082F00AtanDown ^ 2)) = q11EdgeS001G017082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F00AtanDown ^ 2) 4 q11EdgeS001G017082F00AtanP4 q11EdgeS001G017082F00AtanP5 q11EdgeS001G017082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_94110b36796aa180 : q11EdgeS001G017082F00AtanP6 = N3.frac (9723244051247885243622306257628842968460859989584467664565601734078015916186102226956797421124732740173533287107944488525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanP6_exact : (q11EdgeS001G017082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G017082F00AtanP6 = N3.frac (9723244051247885243622306257628842968460859989584467664565601734078015916186102226956797421124732740173533287107944488525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_94110b36796aa180
  have hBridge2 : q11EdgeS001G017082F00AtanP5 = N3.frac (6655427989613445216064538267065109611424752427273622372853222106948235943223173032472754864597320556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1ced7cef5d26ae5
  have hBridge3 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38222368825 : Int) * (38222368825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1460949478594331880625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F00AtanDown ^ 2) = (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanDown) := pow_two q11EdgeS001G017082F00AtanDown
  have hBridge10 : (q11EdgeS001G017082F00AtanDown ^ 2) = N3.frac (1460949478594331880625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6655427989613445216064538267065109611424752427273622372853222106948235943223173032472754864597320556640625 : Int) * (1460949478594331880625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9723244051247885243622306257628842968460859989584467664565601734078015916186102226956797421124732740173533287107944488525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F00AtanP5 * (q11EdgeS001G017082F00AtanDown ^ 2)) = N3.frac (9723244051247885243622306257628842968460859989584467664565601734078015916186102226956797421124732740173533287107944488525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9723244051247885243622306257628842968460859989584467664565601734078015916186102226956797421124732740173533287107944488525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9723244051247885243622306257628842968460859989584467664565601734078015916186102226956797421124732740173533287107944488525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F00AtanP5 * (q11EdgeS001G017082F00AtanDown ^ 2)) = q11EdgeS001G017082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F00AtanDown ^ 2) 5 q11EdgeS001G017082F00AtanP5 q11EdgeS001G017082F00AtanP6 q11EdgeS001G017082F00AtanP5_exact hBridge19
def q11EdgeS001G017082F00AtanSeries : QI := ⟨((1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675 : Rat) / (9009 * 2 ^ 520)), ((1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G017082F00AtanShifted : QI := ⟨((1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675 : Rat) / (9009 * 2 ^ 520)), ((1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G017082F00AtanPositive : QI := ⟨((4529799734439346725390659433947919949519755804144919278040654873384921800670467696996985003183574666765572871219274747934876615308728496044626300017223108653820866240130374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4529799734442028823146044807240058422300663804854415415295233147570121922624742955625571496277263596382908571486802870576960579293245633227978200582325771356581820005254374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G017082F00AtanValue : QI := ⟨((211112730381 : Rat) / 137438953472), ((844450921525 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1375b99e4e74ba24 : q11EdgeS001G017082F00AtanSeries.lo = N3.frac (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3d99c052b48d007 : q11EdgeS001G017082F00AtanSeries.hi = N3.frac (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanSeries_exact : atser q11EdgeS001G017082F00AtanRatio = q11EdgeS001G017082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082F00AtanRatio q11EdgeS001G017082F00AtanDown q11EdgeS001G017082F00AtanUp q11EdgeS001G017082F00AtanH0 q11EdgeS001G017082F00AtanP6 q11EdgeS001G017082F00AtanSeries
    q11EdgeS001G017082F00AtanDown_exact q11EdgeS001G017082F00AtanUp_exact q11EdgeS001G017082F00AtanH0_exact q11EdgeS001G017082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F00AtanDown = N3.frac (38222368825) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082F00AtanUp = N3.frac (19111184413) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G017082F00AtanH0 = N3.frac (1788778836266691741699922795523922482463498837255480714219043623535185693441013089911277932082412582503887838319476131110193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a457363782f1d995
  have hBridge7 : q11EdgeS001G017082F00AtanP6 = N3.frac (9723244051247885243622306257628842968460859989584467664565601734078015916186102226956797421124732740173533287107944488525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_94110b36796aa180
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38222368825 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38222368825 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (38222368825 : Int) * (1788778836266691741699922795523922482463498837255480714219043623535185693441013089911277932082412582503887838319476131110193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (68371364426139777813836081564540424235429447157537634611554707217526317939565785704241751647137274024284342952678984864077853562933225 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanH0) = N3.frac (68371364426139777813836081564540424235429447157537634611554707217526317939565785704241751647137274024284342952678984864077853562933225) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38222368825 : Int) * (9723244051247885243622306257628842968460859989584467664565601734078015916186102226956797421124732740173533287107944488525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (371645420302283871283006768776195105898518833098583181566312812887989495672685486657896568371038381124465683803254471828043460845947265625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanP6) = N3.frac (371645420302283871283006768776195105898518833098583181566312812887989495672685486657896568371038381124465683803254471828043460845947265625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (371645420302283871283006768776195105898518833098583181566312812887989495672685486657896568371038381124465683803254471828043460845947265625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (371645420302283871283006768776195105898518833098583181566312812887989495672685486657896568371038381124465683803254471828043460845947265625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanP6) / (13 : Rat)) = N3.frac (371645420302283871283006768776195105898518833098583181566312812887989495672685486657896568371038381124465683803254471828043460845947265625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((68371364426139777813836081564540424235429447157537634611554707217526317939565785704241751647137274024284342952678984864077853562933225 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (371645420302283871283006768776195105898518833098583181566312812887989495672685486657896568371038381124465683803254471828043460845947265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanH0) - ((q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanP6) / (13 : Rat))) = N3.frac (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((68371364426139777813836081564540424235429447157537634611554707217526317939565785704241751647137274024284342952678984864077853562933225 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (371645420302283871283006768776195105898518833098583181566312812887989495672685486657896568371038381124465683803254471828043460845947265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1074526801101539905764513263738918205426992628483849755152632511703364644485127107713310444976850423478714889710648350920516449654490077849403109781574535346925 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanH0) + ((q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanP6) / (13 : Rat))) = N3.frac (1074526801101539905764513263738918205426992628483849755152632511703364644485127107713310444976850423478714889710648350920516449654490077849403109781574535346925) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19111184413 : Int) * 1099511627776 - (38222368825 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G017082F00AtanUp - q11EdgeS001G017082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1074526801101539905764513263738918205426992628483849755152632511703364644485127107713310444976850423478714889710648350920516449654490077849403109781574535346925 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanH0) + ((q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G017082F00AtanUp - q11EdgeS001G017082F00AtanDown)) = N3.frac (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082F00AtanSeries.lo = N3.frac (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1375b99e4e74ba24
  have hBridge52 : q11EdgeS001G017082F00AtanSeries.hi = N3.frac (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3d99c052b48d007
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanH0) - ((q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanP6) / (13 : Rat))) = q11EdgeS001G017082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanH0) + ((q11EdgeS001G017082F00AtanDown * q11EdgeS001G017082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G017082F00AtanUp - q11EdgeS001G017082F00AtanDown)) = q11EdgeS001G017082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c99479b924a2dcdf : q11EdgeS001G017082F00AtanShifted.lo = N3.frac (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f55e0ad69ccc3dc : q11EdgeS001G017082F00AtanShifted.hi = N3.frac (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanShifted_exact : atanS q11EdgeS001G017082F00AtanReduced = q11EdgeS001G017082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082F00AtanReduced q11EdgeS001G017082F00AtanRatio q11EdgeS001G017082F00AtanIndex q11EdgeS001G017082F00AtanSeries q11EdgeS001G017082F00AtanShifted
    q11EdgeS001G017082F00AtanIndex_exact q11EdgeS001G017082F00AtanRatio_exact q11EdgeS001G017082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F00AtanSeries.lo = N3.frac (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1375b99e4e74ba24
  have hBridge5 : q11EdgeS001G017082F00AtanSeries.hi = N3.frac (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3d99c052b48d007
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082F00AtanSeries.lo) = N3.frac (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082F00AtanSeries.hi) = N3.frac (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082F00AtanShifted.lo = N3.frac (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c99479b924a2dcdf
  have hBridge17 : q11EdgeS001G017082F00AtanShifted.hi = N3.frac (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f55e0ad69ccc3dc
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082F00AtanSeries.lo) = q11EdgeS001G017082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082F00AtanSeries.hi) = q11EdgeS001G017082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_814c1a315ddbba10 : q11EdgeS001G017082F00AtanPositive.lo = N3.frac (4529799734439346725390659433947919949519755804144919278040654873384921800670467696996985003183574666765572871219274747934876615308728496044626300017223108653820866240130374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13450fbf6554f880 : q11EdgeS001G017082F00AtanPositive.hi = N3.frac (4529799734442028823146044807240058422300663804854415415295233147570121922624742955625571496277263596382908571486802870576960579293245633227978200582325771356581820005254374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F00AtanPositive_exact : atanP q11EdgeS001G017082F00AtanMagnitude = q11EdgeS001G017082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082F00AtanMagnitude q11EdgeS001G017082F00AtanReduced q11EdgeS001G017082F00AtanShifted q11EdgeS001G017082F00AtanPositive
    q11EdgeS001G017082F00AtanReduced_exact q11EdgeS001G017082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F00AtanMagnitude = N3.frac (519121649602598581827) (18046247675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18046247675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18046247674999999999 rfl
  have hInt7 : (1 : Int) * 18046247675000000000 < (519121649602598581827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501075401927598581826 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082F00AtanShifted.lo = N3.frac (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c99479b924a2dcdf
  have hBridge24 : q11EdgeS001G017082F00AtanShifted.hi = N3.frac (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f55e0ad69ccc3dc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1074526801129663738454310037751435014870199263732338875819901236801454789534392081708337713448514261161213888878827231742989201920155168662297817943898903542509 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4529799734439346725390659433947919949519755804144919278040654873384921800670467696996985003183574666765572871219274747934876615308728496044626300017223108653820866240130374307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082F00AtanShifted.hi) = N3.frac (4529799734439346725390659433947919949519755804144919278040654873384921800670467696996985003183574666765572871219274747934876615308728496044626300017223108653820866240130374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1074526801101539905249412711199952759828745246960043338377285409028728354834217549050557003974508338970870245948389154682007011903179379895734873049091625190675 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4529799734442028823146044807240058422300663804854415415295233147570121922624742955625571496277263596382908571486802870576960579293245633227978200582325771356581820005254374749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082F00AtanShifted.lo) = N3.frac (4529799734442028823146044807240058422300663804854415415295233147570121922624742955625571496277263596382908571486802870576960579293245633227978200582325771356581820005254374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082F00AtanPositive.lo = N3.frac (4529799734439346725390659433947919949519755804144919278040654873384921800670467696996985003183574666765572871219274747934876615308728496044626300017223108653820866240130374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_814c1a315ddbba10
  have hBridge46 : q11EdgeS001G017082F00AtanPositive.hi = N3.frac (4529799734442028823146044807240058422300663804854415415295233147570121922624742955625571496277263596382908571486802870576960579293245633227978200582325771356581820005254374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13450fbf6554f880
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4529799734439346725390659433947919949519755804144919278040654873384921800670467696996985003183574666765572871219274747934876615308728496044626300017223108653820866240130374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4529799734439346725390659433947919949519755804144919278040654873384921800670467696996985003183574666765572871219274747934876615308728496044626300017223108653820866240130374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082F00AtanShifted.hi) = q11EdgeS001G017082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4529799734442028823146044807240058422300663804854415415295233147570121922624742955625571496277263596382908571486802870576960579293245633227978200582325771356581820005254374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4529799734442028823146044807240058422300663804854415415295233147570121922624742955625571496277263596382908571486802870576960579293245633227978200582325771356581820005254374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082F00AtanShifted.lo) = q11EdgeS001G017082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082F00AtanValue_exact : atanI q11EdgeS001G017082F00AtanArgument = q11EdgeS001G017082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082F00AtanArgument q11EdgeS001G017082F00AtanMagnitude q11EdgeS001G017082F00AtanPositive q11EdgeS001G017082F00AtanValue
    q11EdgeS001G017082F00AtanMagnitude_exact q11EdgeS001G017082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F00AtanArgument = N3.frac (519121649602598581827) (18046247675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18046247675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18046247674999999999 rfl
  have hInt7 : (0 : Int) * 18046247675000000000 ≤ (519121649602598581827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 519121649602598581827 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082F00AtanPositive.lo = N3.frac (4529799734439346725390659433947919949519755804144919278040654873384921800670467696996985003183574666765572871219274747934876615308728496044626300017223108653820866240130374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_814c1a315ddbba10
  have hBridge10 : q11EdgeS001G017082F00AtanPositive.hi = N3.frac (4529799734442028823146044807240058422300663804854415415295233147570121922624742955625571496277263596382908571486802870576960579293245633227978200582325771356581820005254374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13450fbf6554f880
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1688901843048 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4529799734439346725390659433947919949519755804144919278040654873384921800670467696996985003183574666765572871219274747934876615308728496044626300017223108653820866240130374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2449622950527251398152068593123828018038584896795620052346893257672548643288943628588380138351378331551555404454660861065982154551965310740138462843417278400112748749737951232 rfl
  have hInt13 : (4529799734439346725390659433947919949519755804144919278040654873384921800670467696996985003183574666765572871219274747934876615308728496044626300017223108653820866240130374307 : Int) * 1099511627776 < ((1688901843048 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 499374648126382812542814004748156058193387922484577016498603935845258293892027677905957887825028723625678409275858006906221671870222839861605207661851559999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G017082F00AtanPositive.lo) = N3.frac (1688901843048) 1099511627776 := root129_rdn_cert (1688901843048 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1688901843050 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4529799734442028823146044807240058422300663804854415415295233147570121922624742955625571496277263596382908571486802870576960579293245633227978200582325771356581820005254374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2449623020751744846077754186582669217206472851081096941275622242413645563188496749543339188322843865761006392779243074576774693964521118297717721202728363705878453218101428223 rfl
  have hInt17 : (4529799734442028823146044807240058422300663804854415415295233147570121922624742955625571496277263596382908571486802870576960579293245633227978200582325771356581820005254374749 : Int) * 1099511627776 ≤ (1688901843050 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 499374577901889364617128411289314859025499968199100127569874951104161373992474556950998837853563189416227420951275793395429132457667032304025949302540474694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G017082F00AtanPositive.hi) = N3.frac (1688901843050) 1099511627776 := root129_rup_cert (1688901843050 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082F00AtanValue.lo = N3.frac (211112730381) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G017082F00AtanValue.hi = N3.frac (844450921525) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688901843048 : Int) * 137438953472 = (211112730381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082F00AtanPositive.lo) = q11EdgeS001G017082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688901843050 : Int) * 549755813888 = (844450921525 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082F00AtanPositive.hi) = q11EdgeS001G017082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082F00 : EV := ⟨⟨((95071058187 : Rat) / 274877906944), ((23767764547 : Rat) / 68719476736)⟩, ⟨((585934047689 : Rat) / 549755813888), ((1171868095379 : Rat) / 1099511627776)⟩, ⟨((211112730381 : Rat) / 137438953472), ((844450921525 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G017082F00AtU_exact : edge q11EdgeS001G017082F00U q11EdgeS001G017082Y = q11EdgeS001G017082F00 := by
  refine q11Edge082_exact q11EdgeS001G017082F00U q11EdgeS001G017082Y q11EdgeS001G017082F00LogArgument q11EdgeS001G017082F00AtanArgument q11EdgeS001G017082F00LogValue q11EdgeS001G017082F00AtanValue q11EdgeS001G017082F00
    q11EdgeS001G017082F00LogArgument_exact q11EdgeS001G017082F00AtanArgument_exact q11EdgeS001G017082F00LogValue_exact q11EdgeS001G017082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F00U = N3.frac (3633851547218190072789) (1252434383128044805000) := rfl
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
  have hInt18 : (0 : Int) * 1252434383128044805000 ≤ (3633851547218190072789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633851547218190072789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082F00LogValue.lo = N3.frac (585934047689) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G017082F00LogValue.hi = N3.frac (1171868095379) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (585934047689 : Int) * (549755813888 : Int) = (585934047689 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.lo) = N3.frac (585934047689) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1171868095379 : Int) * (1099511627776 : Int) = (1171868095379 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.hi) = N3.frac (1171868095379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082F00AtanValue.lo = N3.frac (211112730381) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G017082F00AtanValue.hi = N3.frac (844450921525) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((585934047689 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36178233801 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.lo) - (1 : Rat)) = N3.frac (36178233801) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688533083637873487090905251840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633851547218190072789 : Int) * (36178233801 : Int) * (688533083637873487090905251840000 : Int) = (131466330873385271613417650140989 : Int) * 1252434383128044805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.lo) - (1 : Rat))) = N3.frac (131466330873385271613417650140989) (688533083637873487090905251840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537916471592088661789769728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (211112730381 : Int) * (537916471592088661789769728 : Int) = (83339213558147380622578125 : Int) * 250486876625608961 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082F00AtanValue.lo) = N3.frac (83339213558147380622578125) (537916471592088661789769728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688533083637873487090905251840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537916471592088661789769728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688533083637873487090905251840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((131466330873385271613417650140989 : Int) * 537916471592088661789769728 + (83339213558147380622578125 : Int) * 688533083637873487090905251840000) * (688533083637873487090905251840000 : Int) = (238140524227813918810317650140989 : Int) * 688533083637873487090905251840000 * 537916471592088661789769728 := rfl
  have hBridge57 : ((q11EdgeS001G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F00AtanValue.lo)) = N3.frac (238140524227813918810317650140989) (688533083637873487090905251840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1171868095379 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72356467603 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.hi) - (1 : Rat)) = N3.frac (72356467603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633851547218190072789 : Int) * (72356467603 : Int) * (1377066167275746974181810503680000 : Int) = (262932661750404394774053490354767 : Int) * 1252434383128044805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.hi) - (1 : Rat))) = N3.frac (262932661750404394774053490354767) (1377066167275746974181810503680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (844450921525 : Int) * (2151665886368354647159078912 : Int) = (333356854232984284158203125 : Int) * 250486876625608961 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082F00AtanValue.hi) = N3.frac (333356854232984284158203125) (2151665886368354647159078912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((262932661750404394774053490354767 : Int) * 2151665886368354647159078912 + (333356854232984284158203125 : Int) * 1377066167275746974181810503680000) * (1377066167275746974181810503680000 : Int) = (476281048459514336635303490354767 : Int) * 1377066167275746974181810503680000 * 2151665886368354647159078912 := rfl
  have hBridge77 : ((q11EdgeS001G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F00AtanValue.hi)) = N3.frac (476281048459514336635303490354767) (1377066167275746974181810503680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688533083637873487090905251840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (380284232748 : Int) * 688533083637873487090905251840000 ≤ (238140524227813918810317650140989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310415612505678665403976032190464 rfl
  have hInt80 : (238140524227813918810317650140989 : Int) * 1099511627776 < ((380284232748 : Int)+1) * 688533083637873487090905251840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378117471132194821686929219649535 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F00AtanValue.lo))) = N3.frac (380284232748) 1099511627776 := root129_rdn_cert (380284232748 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377066167275746974181810503680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((380284232752 : Int)-1) * 1377066167275746974181810503680000 < (476281048459514336635303490354767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762883581151758175722517867528191 rfl
  have hInt84 : (476281048459514336635303490354767 : Int) * 1099511627776 ≤ (380284232752 : Int) * 1377066167275746974181810503680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 614182586123988798459292636151808 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F00AtanValue.hi))) = N3.frac (380284232752) 1099511627776 := root129_rup_cert (380284232752 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082F00.g.lo = N3.frac (95071058187) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (380284232748 : Int) * 274877906944 = (95071058187 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F00AtanValue.lo))) = q11EdgeS001G017082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082F00.g.hi = N3.frac (23767764547) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (380284232752 : Int) * 68719476736 = (23767764547 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F00AtanValue.hi))) = q11EdgeS001G017082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082F00.l.lo = N3.frac (585934047689) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (585934047689 : Int) * 549755813888 = (585934047689 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.lo) = q11EdgeS001G017082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082F00.l.hi = N3.frac (1171868095379) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1171868095379 : Int) * 1099511627776 = (1171868095379 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F00LogValue.hi) = q11EdgeS001G017082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082F00.a.lo = N3.frac (211112730381) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (211112730381 : Int) * 137438953472 = (211112730381 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G017082F00AtanValue.lo = q11EdgeS001G017082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082F00.a.hi = N3.frac (844450921525) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (844450921525 : Int) * 549755813888 = (844450921525 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G017082F00AtanValue.hi = q11EdgeS001G017082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082F00_exact : edge (q11EdgeS001G017082X + frequencyEdge 0) q11EdgeS001G017082Y = q11EdgeS001G017082F00 := by
  rw [q11EdgeS001G017082F00U_exact]
  exact q11EdgeS001G017082F00AtU_exact

end Li2Lean.P0.Q11Data
end
