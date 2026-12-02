/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G017.Coordinates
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
def q11EdgeS000G017082P03U : Rat := ((556643851241469933591 : Rat) / 312556306448052201250)
def q11EdgeS000G017082P03LogArgument : Rat := ((309944651076257754957651289210441950155281 : Rat) / 97691444700448718036487940044970501562500)
def q11EdgeS000G017082P03AtanArgument : Rat := ((556643851241469933591 : Rat) / 9605933131250000000)
theorem q11EdgeS000G017082P03U_exact : q11EdgeS000G017082X - pinnedEdge 3 = q11EdgeS000G017082P03U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312556306448052201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 32 - (20 : Int) * 1250225225792208805000) * (312556306448052201250 : Int) = (556643851241469933591 : Int) * 1250225225792208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G017082X - pinnedEdge 3) = N3.frac (556643851241469933591) (312556306448052201250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082P03U = N3.frac (556643851241469933591) (312556306448052201250) := rfl
  have hInt9 : (312556306448052201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312556306448052201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556643851241469933591 : Int) * 312556306448052201250 = (556643851241469933591 : Int) * 312556306448052201250 := rfl
  have hBridge12 : (q11EdgeS000G017082X - pinnedEdge 3) = q11EdgeS000G017082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082P03LogArgument_exact : q11EdgeS000G017082P03U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082P03LogArgument := by
  have hBridge1 : q11EdgeS000G017082P03U = N3.frac (556643851241469933591) (312556306448052201250) := rfl
  have hInt2 : (312556306448052201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312556306448052201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97691444700448718036487940044970501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556643851241469933591 : Int) * (556643851241469933591 : Int) * (97691444700448718036487940044970501562500 : Int) = (309852377124935708527924726710441950155281 : Int) * 312556306448052201250 * 312556306448052201250 := rfl
  have hBridge6 : (q11EdgeS000G017082P03U * q11EdgeS000G017082P03U) = N3.frac (309852377124935708527924726710441950155281) (97691444700448718036487940044970501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03U ^ 2) = (q11EdgeS000G017082P03U * q11EdgeS000G017082P03U) := pow_two q11EdgeS000G017082P03U
  have hBridge8 : (q11EdgeS000G017082P03U ^ 2) = N3.frac (309852377124935708527924726710441950155281) (97691444700448718036487940044970501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt10 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7684746505000000 : Int) * (7684746505000000 : Int) * (62522524608287179543352281628781121 : Int) = (59055328846109715025000000000000 : Int) * 250045045158441761 * 250045045158441761 := rfl
  have hBridge14 : (q11EdgeS000G017082Y * q11EdgeS000G017082Y) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G017082Y ^ 2) = (q11EdgeS000G017082Y * q11EdgeS000G017082Y) := pow_two q11EdgeS000G017082Y
  have hBridge16 : (q11EdgeS000G017082Y ^ 2) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := hBridge15.trans hBridge14
  have hInt17 : (97691444700448718036487940044970501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97691444700448718036487940044970501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309852377124935708527924726710441950155281 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 97691444700448718036487940044970501562500) * (97691444700448718036487940044970501562500 : Int) = (309944651076257754957651289210441950155281 : Int) * 97691444700448718036487940044970501562500 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082P03U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (309944651076257754957651289210441950155281) (97691444700448718036487940044970501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082P03LogArgument = N3.frac (309944651076257754957651289210441950155281) (97691444700448718036487940044970501562500) := rfl
  have hInt23 : (97691444700448718036487940044970501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97691444700448718036487940044970501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309944651076257754957651289210441950155281 : Int) * 97691444700448718036487940044970501562500 = (309944651076257754957651289210441950155281 : Int) * 97691444700448718036487940044970501562500 := rfl
  have hBridge26 : ((q11EdgeS000G017082P03U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082P03AtanArgument_exact : q11EdgeS000G017082P03U / q11EdgeS000G017082Y = q11EdgeS000G017082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G017082P03U = N3.frac (556643851241469933591) (312556306448052201250) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (312556306448052201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9605933131250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556643851241469933591 : Int) * 250045045158441761 * (9605933131250000000 : Int) = (556643851241469933591 : Int) * 312556306448052201250 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082P03U / q11EdgeS000G017082Y) = N3.frac (556643851241469933591) (9605933131250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082P03AtanArgument = N3.frac (556643851241469933591) (9605933131250000000) := rfl
  have hInt10 : (9605933131250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9605933131250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (556643851241469933591 : Int) * 9605933131250000000 = (556643851241469933591 : Int) * 9605933131250000000 := rfl
  have hBridge13 : (q11EdgeS000G017082P03U / q11EdgeS000G017082Y) = q11EdgeS000G017082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082P03LogK : Int := 2
def q11EdgeS000G017082P03LogDown : Rat := ((872102334217 : Rat) / 1099511627776)
def q11EdgeS000G017082P03LogUp : Rat := ((436051167109 : Rat) / 549755813888)
def q11EdgeS000G017082P03LogY : Rat := ((-227409293559 : Rat) / 1971613961993)
theorem q11EdgeS000G017082P03LogK_exact : logRed q11EdgeS000G017082P03LogArgument = q11EdgeS000G017082P03LogK := by
  have hBridge1 : q11EdgeS000G017082P03LogArgument = N3.frac (309944651076257754957651289210441950155281) (97691444700448718036487940044970501562500) := rfl
  have hInt2 : (97691444700448718036487940044970501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (48577974592337138974732208570886655031121 : Int) * 309944651076257754957651289210441950155281 + (-154122844955164138301428063131619495793816 : Int) * 97691444700448718036487940044970501562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082P03LogArgument.num = (309944651076257754957651289210441950155281 : Int) ∧ q11EdgeS000G017082P03LogArgument.den = (97691444700448718036487940044970501562500 : Nat) := N3.canonical hInt2 (48577974592337138974732208570886655031121) (-154122844955164138301428063131619495793816) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 309944651076257754957651289210441950155281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (309944651076257754957651289210441950155281 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 309944651076257754957651289210441950155281 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97691444700448718036487940044970501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97691444700448718036487940044970501562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97691444700448718036487940044970501562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97691444700448718036487940044970501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195382889400897436072975880089941003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309944651076257754957651289210441950155281 : Int) * 1 * (195382889400897436072975880089941003125000 : Int) = (309944651076257754957651289210441950155281 : Int) * 97691444700448718036487940044970501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082P03LogArgument / pow2z (1 : Int)) = N3.frac (309944651076257754957651289210441950155281) (195382889400897436072975880089941003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195382889400897436072975880089941003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195382889400897436072975880089941003124999 rfl
  have hInt41 : (4 : Int) * 195382889400897436072975880089941003125000 < (309944651076257754957651289210441950155281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148302395625183520581050347271561837965842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G017082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G017082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 309944651076257754957651289210441950155281 : Int) - (Nat.log2 97691444700448718036487940044970501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G017082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G017082P03LogDown_exact : rdn (q11EdgeS000G017082P03LogArgument / pow2z q11EdgeS000G017082P03LogK) = q11EdgeS000G017082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G017082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P03LogArgument = N3.frac (309944651076257754957651289210441950155281) (97691444700448718036487940044970501562500) := rfl
  have hInt10 : (97691444700448718036487940044970501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309944651076257754957651289210441950155281 : Int) * 1 * (390765778801794872145951760179882006250000 : Int) = (309944651076257754957651289210441950155281 : Int) * 97691444700448718036487940044970501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P03LogArgument / pow2z q11EdgeS000G017082P03LogK) = N3.frac (309944651076257754957651289210441950155281) (390765778801794872145951760179882006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390765778801794872145951760179882006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872102334217 : Int) * 390765778801794872145951760179882006250000 ≤ (309944651076257754957651289210441950155281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151309072324896985603084977326885416435056 rfl
  have hInt18 : (309944651076257754957651289210441950155281 : Int) * 1099511627776 < ((872102334217 : Int)+1) * 390765778801794872145951760179882006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239456706476897886542866782852996589814943 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082P03LogArgument / pow2z q11EdgeS000G017082P03LogK)) = N3.frac (872102334217) 1099511627776 := root129_rdn_cert (872102334217 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P03LogDown = N3.frac (872102334217) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872102334217 : Int) * 1099511627776 = (872102334217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082P03LogArgument / pow2z q11EdgeS000G017082P03LogK)) = q11EdgeS000G017082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P03LogUp_exact : rup (q11EdgeS000G017082P03LogArgument / pow2z q11EdgeS000G017082P03LogK) = q11EdgeS000G017082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G017082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P03LogArgument = N3.frac (309944651076257754957651289210441950155281) (97691444700448718036487940044970501562500) := rfl
  have hInt10 : (97691444700448718036487940044970501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390765778801794872145951760179882006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309944651076257754957651289210441950155281 : Int) * 1 * (390765778801794872145951760179882006250000 : Int) = (309944651076257754957651289210441950155281 : Int) * 97691444700448718036487940044970501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P03LogArgument / pow2z q11EdgeS000G017082P03LogK) = N3.frac (309944651076257754957651289210441950155281) (390765778801794872145951760179882006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390765778801794872145951760179882006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872102334218 : Int)-1) * 390765778801794872145951760179882006250000 < (309944651076257754957651289210441950155281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151309072324896985603084977326885416435055 rfl
  have hInt18 : (309944651076257754957651289210441950155281 : Int) * 1099511627776 ≤ (872102334218 : Int) * 390765778801794872145951760179882006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239456706476897886542866782852996589814944 rfl
  have hBridge19 : (rup (q11EdgeS000G017082P03LogArgument / pow2z q11EdgeS000G017082P03LogK)) = N3.frac (872102334218) 1099511627776 := root129_rup_cert (872102334218 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P03LogUp = N3.frac (436051167109) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872102334218 : Int) * 549755813888 = (436051167109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082P03LogArgument / pow2z q11EdgeS000G017082P03LogK)) = q11EdgeS000G017082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P03LogY_exact : logCoordinate q11EdgeS000G017082P03LogDown = q11EdgeS000G017082P03LogY := by
  have hBridge1 : q11EdgeS000G017082P03LogDown = N3.frac (872102334217) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((872102334217 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227409293559 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082P03LogDown - (1 : Rat)) = N3.frac (-227409293559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((872102334217 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971613961993 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082P03LogDown + (1 : Rat)) = N3.frac (1971613961993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227409293559 : Int) * 1099511627776 * (1971613961993 : Int) = (-227409293559 : Int) * 1099511627776 * (1971613961993 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082P03LogDown - (1 : Rat)) / (q11EdgeS000G017082P03LogDown + (1 : Rat))) = N3.frac (-227409293559) (1971613961993) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082P03LogDown = ((q11EdgeS000G017082P03LogDown - (1 : Rat)) / (q11EdgeS000G017082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082P03LogDown = N3.frac (-227409293559) (1971613961993) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt23 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227409293559 : Int) * 1971613961993 = (-227409293559 : Int) * 1971613961993 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082P03LogDown = q11EdgeS000G017082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082P03LogH0 : Rat := ((49036407100320570902638193933730567944904450805496310851179161021894166941576943933116414076373598815599892803959822365123284 : Rat) / 48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695)
def q11EdgeS000G017082P03LogH1 : Rat := ((12659707288124032207494308383210029982254331167509352372826981562796996742061807844422295414432776407 : Rat) / 37675499929264556817108915492106211039801166314431526149502654599308736035222543761285772279948072165)
def q11EdgeS000G017082P03LogH2 : Rat := ((652340310941724932005266843717156430721899885626118217327346812125154236064 : Rat) / 3230680417174677302013126852214798307910385868798981754856930065877726250695)
def q11EdgeS000G017082P03LogH3 : Rat := ((167957473209846300814362718278768014291469980396695 : Rat) / 1163531820561105127882654181364290842451903870656877)
def q11EdgeS000G017082P03LogH4 : Rat := ((43225312647556114283830868 : Rat) / 384838899897447750004672851)
def q11EdgeS000G017082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P03LogP1 : Rat := ((51714986797003438886481 : Rat) / 3887261615125734848532049)
def q11EdgeS000G017082P03LogP2 : Rat := ((2674439859414240003146922605408654229204563361 : Rat) / 15110802864429936725748755602133647304570180138401)
def q11EdgeS000G017082P03LogP3 : Rat := ((138308622018987155011609128160415105602456699144774159765325650822641 : Rat) / 58739643948630496400238670040269060143825197614526940997398728470504113649)
def q11EdgeS000G017082P03LogP4 : Rat := ((7152628561623659832388425278393230158299295974942201339513661498818126616184053506663616321 : Rat) / 228336363207663980709751002982461885089704038269281976663652452117022642637712386432034983514836801)
def q11EdgeS000G017082P03LogP5 : Rat := ((369898091628237266192450828326934290292261056459124482049944765263449482681875709472148611178200559990580857856401 : Rat) / 887603180034560304073390086859364491860237042848034128612808239077204701405122454868317263722884297988391906862626653135249)
def q11EdgeS000G017082P03LogP6 : Rat := ((19129274924791058491072617092411690039448636552239955545478337091088971905789743661376594412303554629635899147792369674937016760038214881 : Rat) / 3450345771211883294825427886483632751140191515548355506722756981790758462157505087373025721373948856816703678299397696842801285934197904631108095201)
theorem q11EdgeS000G017082P03LogH6_exact : hsum (q11EdgeS000G017082P03LogY ^ 2) 6 0 = q11EdgeS000G017082P03LogH6 := by
  have hBridge1 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt2 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge6 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge8 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082P03LogH5_exact : hsum (q11EdgeS000G017082P03LogY ^ 2) 5 1 = q11EdgeS000G017082P03LogH5 := by
  have hBridge1 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt2 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge6 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge8 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51714986797003438886481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3887261615125734848532049 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH6)) = q11EdgeS000G017082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P03LogY ^ 2) 5 0 q11EdgeS000G017082P03LogH6 q11EdgeS000G017082P03LogH5 q11EdgeS000G017082P03LogH6_exact hBridge32
theorem q11EdgeS000G017082P03LogH4_exact : hsum (q11EdgeS000G017082P03LogY ^ 2) 4 2 = q11EdgeS000G017082P03LogH4 := by
  have hBridge1 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt2 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge6 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge8 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P03LogH4 = N3.frac (43225312647556114283830868) (384838899897447750004672851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42759877766383083333852539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51714986797003438886481 : Int) * (1 : Int) * (42759877766383083333852539 : Int) = (51714986797003438886481 : Int) * 3887261615125734848532049 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH5) = N3.frac (51714986797003438886481) (42759877766383083333852539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42759877766383083333852539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384838899897447750004672851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42759877766383083333852539 + (51714986797003438886481 : Int) * 9) * (384838899897447750004672851 : Int) = (43225312647556114283830868 : Int) * 9 * 42759877766383083333852539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH5)) = N3.frac (43225312647556114283830868) (384838899897447750004672851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384838899897447750004672851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384838899897447750004672851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43225312647556114283830868 : Int) * 384838899897447750004672851 = (43225312647556114283830868 : Int) * 384838899897447750004672851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH5)) = q11EdgeS000G017082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P03LogY ^ 2) 4 1 q11EdgeS000G017082P03LogH5 q11EdgeS000G017082P03LogH4 q11EdgeS000G017082P03LogH5_exact hBridge32
theorem q11EdgeS000G017082P03LogH3_exact : hsum (q11EdgeS000G017082P03LogY ^ 2) 3 3 = q11EdgeS000G017082P03LogH3 := by
  have hBridge1 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt2 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge6 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge8 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P03LogH3 = N3.frac (167957473209846300814362718278768014291469980396695) (1163531820561105127882654181364290842451903870656877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P03LogH4 = N3.frac (43225312647556114283830868) (384838899897447750004672851) := rfl
  have hInt19 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384838899897447750004672851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166218831508729303983236311623470120350271981522411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51714986797003438886481 : Int) * (43225312647556114283830868 : Int) * (166218831508729303983236311623470120350271981522411 : Int) = (248377385873856690160915236471127705885428410612 : Int) * 3887261615125734848532049 * 384838899897447750004672851 := rfl
  have hBridge23 : ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH4) = N3.frac (248377385873856690160915236471127705885428410612) (166218831508729303983236311623470120350271981522411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166218831508729303983236311623470120350271981522411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1163531820561105127882654181364290842451903870656877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166218831508729303983236311623470120350271981522411 + (248377385873856690160915236471127705885428410612 : Int) * 7) * (1163531820561105127882654181364290842451903870656877 : Int) = (167957473209846300814362718278768014291469980396695 : Int) * 7 * 166218831508729303983236311623470120350271981522411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH4)) = N3.frac (167957473209846300814362718278768014291469980396695) (1163531820561105127882654181364290842451903870656877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1163531820561105127882654181364290842451903870656877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1163531820561105127882654181364290842451903870656877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167957473209846300814362718278768014291469980396695 : Int) * 1163531820561105127882654181364290842451903870656877 = (167957473209846300814362718278768014291469980396695 : Int) * 1163531820561105127882654181364290842451903870656877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH4)) = q11EdgeS000G017082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P03LogY ^ 2) 3 2 q11EdgeS000G017082P03LogH4 q11EdgeS000G017082P03LogH3 q11EdgeS000G017082P03LogH4_exact hBridge32
theorem q11EdgeS000G017082P03LogH2_exact : hsum (q11EdgeS000G017082P03LogY ^ 2) 2 4 = q11EdgeS000G017082P03LogH2 := by
  have hBridge1 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt2 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge6 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge8 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P03LogH2 = N3.frac (652340310941724932005266843717156430721899885626118217327346812125154236064) (3230680417174677302013126852214798307910385868798981754856930065877726250695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P03LogH3 = N3.frac (167957473209846300814362718278768014291469980396695) (1163531820561105127882654181364290842451903870656877) := rfl
  have hInt19 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1163531820561105127882654181364290842451903870656877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646136083434935460402625370442959661582077173759796350971386013175545250139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51714986797003438886481 : Int) * (167957473209846300814362718278768014291469980396695 : Int) * (646136083434935460402625370442959661582077173759796350971386013175545250139 : Int) = (1240845501357894320528294654839353827964542373264373271192159789921797185 : Int) * 3887261615125734848532049 * 1163531820561105127882654181364290842451903870656877 := rfl
  have hBridge23 : ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH3) = N3.frac (1240845501357894320528294654839353827964542373264373271192159789921797185) (646136083434935460402625370442959661582077173759796350971386013175545250139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (646136083434935460402625370442959661582077173759796350971386013175545250139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3230680417174677302013126852214798307910385868798981754856930065877726250695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 646136083434935460402625370442959661582077173759796350971386013175545250139 + (1240845501357894320528294654839353827964542373264373271192159789921797185 : Int) * 5) * (3230680417174677302013126852214798307910385868798981754856930065877726250695 : Int) = (652340310941724932005266843717156430721899885626118217327346812125154236064 : Int) * 5 * 646136083434935460402625370442959661582077173759796350971386013175545250139 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH3)) = N3.frac (652340310941724932005266843717156430721899885626118217327346812125154236064) (3230680417174677302013126852214798307910385868798981754856930065877726250695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3230680417174677302013126852214798307910385868798981754856930065877726250695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3230680417174677302013126852214798307910385868798981754856930065877726250695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (652340310941724932005266843717156430721899885626118217327346812125154236064 : Int) * 3230680417174677302013126852214798307910385868798981754856930065877726250695 = (652340310941724932005266843717156430721899885626118217327346812125154236064 : Int) * 3230680417174677302013126852214798307910385868798981754856930065877726250695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH3)) = q11EdgeS000G017082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P03LogY ^ 2) 2 3 q11EdgeS000G017082P03LogH3 q11EdgeS000G017082P03LogH2 q11EdgeS000G017082P03LogH3_exact hBridge32
theorem q11EdgeS000G017082P03LogH1_exact : hsum (q11EdgeS000G017082P03LogY ^ 2) 1 5 = q11EdgeS000G017082P03LogH1 := by
  have hBridge1 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt2 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge6 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge8 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P03LogH1 = N3.frac (12659707288124032207494308383210029982254331167509352372826981562796996742061807844422295414432776407) (37675499929264556817108915492106211039801166314431526149502654599308736035222543761285772279948072165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P03LogH2 = N3.frac (652340310941724932005266843717156430721899885626118217327346812125154236064) (3230680417174677302013126852214798307910385868798981754856930065877726250695) := rfl
  have hInt19 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3230680417174677302013126852214798307910385868798981754856930065877726250695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12558499976421518939036305164035403679933722104810508716500884866436245345074181253761924093316024055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51714986797003438886481 : Int) * (652340310941724932005266843717156430721899885626118217327346812125154236064 : Int) * (12558499976421518939036305164035403679933722104810508716500884866436245345074181253761924093316024055 : Int) = (33735770567504422819334406391542100773536354232947885442032232120250465662542196886790440372250784 : Int) * 3887261615125734848532049 * 3230680417174677302013126852214798307910385868798981754856930065877726250695 := rfl
  have hBridge23 : ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH2) = N3.frac (33735770567504422819334406391542100773536354232947885442032232120250465662542196886790440372250784) (12558499976421518939036305164035403679933722104810508716500884866436245345074181253761924093316024055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12558499976421518939036305164035403679933722104810508716500884866436245345074181253761924093316024055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37675499929264556817108915492106211039801166314431526149502654599308736035222543761285772279948072165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12558499976421518939036305164035403679933722104810508716500884866436245345074181253761924093316024055 + (33735770567504422819334406391542100773536354232947885442032232120250465662542196886790440372250784 : Int) * 3) * (37675499929264556817108915492106211039801166314431526149502654599308736035222543761285772279948072165 : Int) = (12659707288124032207494308383210029982254331167509352372826981562796996742061807844422295414432776407 : Int) * 3 * 12558499976421518939036305164035403679933722104810508716500884866436245345074181253761924093316024055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH2)) = N3.frac (12659707288124032207494308383210029982254331167509352372826981562796996742061807844422295414432776407) (37675499929264556817108915492106211039801166314431526149502654599308736035222543761285772279948072165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37675499929264556817108915492106211039801166314431526149502654599308736035222543761285772279948072165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37675499929264556817108915492106211039801166314431526149502654599308736035222543761285772279948072165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12659707288124032207494308383210029982254331167509352372826981562796996742061807844422295414432776407 : Int) * 37675499929264556817108915492106211039801166314431526149502654599308736035222543761285772279948072165 = (12659707288124032207494308383210029982254331167509352372826981562796996742061807844422295414432776407 : Int) * 37675499929264556817108915492106211039801166314431526149502654599308736035222543761285772279948072165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH2)) = q11EdgeS000G017082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P03LogY ^ 2) 1 4 q11EdgeS000G017082P03LogH2 q11EdgeS000G017082P03LogH1 q11EdgeS000G017082P03LogH2_exact hBridge32
theorem q11EdgeS000G017082P03LogH0_exact : hsum (q11EdgeS000G017082P03LogY ^ 2) 0 6 = q11EdgeS000G017082P03LogH0 := by
  have hBridge1 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt2 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge6 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge8 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P03LogH0 = N3.frac (49036407100320570902638193933730567944904450805496310851179161021894166941576943933116414076373598815599892803959822365123284) (48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P03LogH1 = N3.frac (12659707288124032207494308383210029982254331167509352372826981562796996742061807844422295414432776407) (37675499929264556817108915492106211039801166314431526149502654599308736035222543761285772279948072165) := rfl
  have hInt19 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37675499929264556817108915492106211039801166314431526149502654599308736035222543761285772279948072165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51714986797003438886481 : Int) * (12659707288124032207494308383210029982254331167509352372826981562796996742061807844422295414432776407 : Int) * (48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695 : Int) = (218232198419754178601739156465520892591413448854433777474707872647908364295208915358964571614962426238337926515356442684589 : Int) * 3887261615125734848532049 * 37675499929264556817108915492106211039801166314431526149502654599308736035222543761285772279948072165 := rfl
  have hBridge23 : ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH1) = N3.frac (218232198419754178601739156465520892591413448854433777474707872647908364295208915358964571614962426238337926515356442684589) (48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695 + (218232198419754178601739156465520892591413448854433777474707872647908364295208915358964571614962426238337926515356442684589 : Int) * 1) * (48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695 : Int) = (49036407100320570902638193933730567944904450805496310851179161021894166941576943933116414076373598815599892803959822365123284 : Int) * 1 * 48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH1)) = N3.frac (49036407100320570902638193933730567944904450805496310851179161021894166941576943933116414076373598815599892803959822365123284) (48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49036407100320570902638193933730567944904450805496310851179161021894166941576943933116414076373598815599892803959822365123284 : Int) * 48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695 = (49036407100320570902638193933730567944904450805496310851179161021894166941576943933116414076373598815599892803959822365123284 : Int) * 48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P03LogY ^ 2) * q11EdgeS000G017082P03LogH1)) = q11EdgeS000G017082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P03LogY ^ 2) 0 5 q11EdgeS000G017082P03LogH1 q11EdgeS000G017082P03LogH0 q11EdgeS000G017082P03LogH1_exact hBridge32
theorem q11EdgeS000G017082P03LogP0_exact : (q11EdgeS000G017082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P03LogP0 := by
  have hBridge1 : q11EdgeS000G017082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082P03LogP1_exact : (q11EdgeS000G017082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P03LogP1 := by
  have hBridge1 : q11EdgeS000G017082P03LogP1 = N3.frac (51714986797003438886481) (3887261615125734848532049) := rfl
  have hBridge2 : q11EdgeS000G017082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt4 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge8 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge10 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51714986797003438886481 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1 * 3887261615125734848532049 := rfl
  have hBridge15 : (q11EdgeS000G017082P03LogP0 * (q11EdgeS000G017082P03LogY ^ 2)) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51714986797003438886481 : Int) * 3887261615125734848532049 = (51714986797003438886481 : Int) * 3887261615125734848532049 := rfl
  have hBridge19 : (q11EdgeS000G017082P03LogP0 * (q11EdgeS000G017082P03LogY ^ 2)) = q11EdgeS000G017082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P03LogY ^ 2) 0 q11EdgeS000G017082P03LogP0 q11EdgeS000G017082P03LogP1 q11EdgeS000G017082P03LogP0_exact hBridge19
theorem q11EdgeS000G017082P03LogP2_exact : (q11EdgeS000G017082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P03LogP2 := by
  have hBridge1 : q11EdgeS000G017082P03LogP2 = N3.frac (2674439859414240003146922605408654229204563361) (15110802864429936725748755602133647304570180138401) := rfl
  have hBridge2 : q11EdgeS000G017082P03LogP1 = N3.frac (51714986797003438886481) (3887261615125734848532049) := rfl
  have hBridge3 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt4 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge8 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge10 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge9.trans hBridge8
  have hInt11 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15110802864429936725748755602133647304570180138401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51714986797003438886481 : Int) * (51714986797003438886481 : Int) * (15110802864429936725748755602133647304570180138401 : Int) = (2674439859414240003146922605408654229204563361 : Int) * 3887261615125734848532049 * 3887261615125734848532049 := rfl
  have hBridge15 : (q11EdgeS000G017082P03LogP1 * (q11EdgeS000G017082P03LogY ^ 2)) = N3.frac (2674439859414240003146922605408654229204563361) (15110802864429936725748755602133647304570180138401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15110802864429936725748755602133647304570180138401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15110802864429936725748755602133647304570180138401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2674439859414240003146922605408654229204563361 : Int) * 15110802864429936725748755602133647304570180138401 = (2674439859414240003146922605408654229204563361 : Int) * 15110802864429936725748755602133647304570180138401 := rfl
  have hBridge19 : (q11EdgeS000G017082P03LogP1 * (q11EdgeS000G017082P03LogY ^ 2)) = q11EdgeS000G017082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P03LogY ^ 2) 1 q11EdgeS000G017082P03LogP1 q11EdgeS000G017082P03LogP2 q11EdgeS000G017082P03LogP1_exact hBridge19
theorem q11EdgeS000G017082P03LogP3_exact : (q11EdgeS000G017082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P03LogP3 := by
  have hBridge1 : q11EdgeS000G017082P03LogP3 = N3.frac (138308622018987155011609128160415105602456699144774159765325650822641) (58739643948630496400238670040269060143825197614526940997398728470504113649) := rfl
  have hBridge2 : q11EdgeS000G017082P03LogP2 = N3.frac (2674439859414240003146922605408654229204563361) (15110802864429936725748755602133647304570180138401) := rfl
  have hBridge3 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt4 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge8 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge10 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge9.trans hBridge8
  have hInt11 : (15110802864429936725748755602133647304570180138401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58739643948630496400238670040269060143825197614526940997398728470504113649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2674439859414240003146922605408654229204563361 : Int) * (51714986797003438886481 : Int) * (58739643948630496400238670040269060143825197614526940997398728470504113649 : Int) = (138308622018987155011609128160415105602456699144774159765325650822641 : Int) * 15110802864429936725748755602133647304570180138401 * 3887261615125734848532049 := rfl
  have hBridge15 : (q11EdgeS000G017082P03LogP2 * (q11EdgeS000G017082P03LogY ^ 2)) = N3.frac (138308622018987155011609128160415105602456699144774159765325650822641) (58739643948630496400238670040269060143825197614526940997398728470504113649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58739643948630496400238670040269060143825197614526940997398728470504113649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58739643948630496400238670040269060143825197614526940997398728470504113649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138308622018987155011609128160415105602456699144774159765325650822641 : Int) * 58739643948630496400238670040269060143825197614526940997398728470504113649 = (138308622018987155011609128160415105602456699144774159765325650822641 : Int) * 58739643948630496400238670040269060143825197614526940997398728470504113649 := rfl
  have hBridge19 : (q11EdgeS000G017082P03LogP2 * (q11EdgeS000G017082P03LogY ^ 2)) = q11EdgeS000G017082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P03LogY ^ 2) 2 q11EdgeS000G017082P03LogP2 q11EdgeS000G017082P03LogP3 q11EdgeS000G017082P03LogP2_exact hBridge19
theorem q11EdgeS000G017082P03LogP4_exact : (q11EdgeS000G017082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P03LogP4 := by
  have hBridge1 : q11EdgeS000G017082P03LogP4 = N3.frac (7152628561623659832388425278393230158299295974942201339513661498818126616184053506663616321) (228336363207663980709751002982461885089704038269281976663652452117022642637712386432034983514836801) := rfl
  have hBridge2 : q11EdgeS000G017082P03LogP3 = N3.frac (138308622018987155011609128160415105602456699144774159765325650822641) (58739643948630496400238670040269060143825197614526940997398728470504113649) := rfl
  have hBridge3 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt4 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge8 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge10 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge9.trans hBridge8
  have hInt11 : (58739643948630496400238670040269060143825197614526940997398728470504113649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228336363207663980709751002982461885089704038269281976663652452117022642637712386432034983514836801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138308622018987155011609128160415105602456699144774159765325650822641 : Int) * (51714986797003438886481 : Int) * (228336363207663980709751002982461885089704038269281976663652452117022642637712386432034983514836801 : Int) = (7152628561623659832388425278393230158299295974942201339513661498818126616184053506663616321 : Int) * 58739643948630496400238670040269060143825197614526940997398728470504113649 * 3887261615125734848532049 := rfl
  have hBridge15 : (q11EdgeS000G017082P03LogP3 * (q11EdgeS000G017082P03LogY ^ 2)) = N3.frac (7152628561623659832388425278393230158299295974942201339513661498818126616184053506663616321) (228336363207663980709751002982461885089704038269281976663652452117022642637712386432034983514836801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228336363207663980709751002982461885089704038269281976663652452117022642637712386432034983514836801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228336363207663980709751002982461885089704038269281976663652452117022642637712386432034983514836801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7152628561623659832388425278393230158299295974942201339513661498818126616184053506663616321 : Int) * 228336363207663980709751002982461885089704038269281976663652452117022642637712386432034983514836801 = (7152628561623659832388425278393230158299295974942201339513661498818126616184053506663616321 : Int) * 228336363207663980709751002982461885089704038269281976663652452117022642637712386432034983514836801 := rfl
  have hBridge19 : (q11EdgeS000G017082P03LogP3 * (q11EdgeS000G017082P03LogY ^ 2)) = q11EdgeS000G017082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P03LogY ^ 2) 3 q11EdgeS000G017082P03LogP3 q11EdgeS000G017082P03LogP4 q11EdgeS000G017082P03LogP3_exact hBridge19
theorem q11EdgeS000G017082P03LogP5_exact : (q11EdgeS000G017082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P03LogP5 := by
  have hBridge1 : q11EdgeS000G017082P03LogP5 = N3.frac (369898091628237266192450828326934290292261056459124482049944765263449482681875709472148611178200559990580857856401) (887603180034560304073390086859364491860237042848034128612808239077204701405122454868317263722884297988391906862626653135249) := rfl
  have hBridge2 : q11EdgeS000G017082P03LogP4 = N3.frac (7152628561623659832388425278393230158299295974942201339513661498818126616184053506663616321) (228336363207663980709751002982461885089704038269281976663652452117022642637712386432034983514836801) := rfl
  have hBridge3 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt4 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge8 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge10 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge9.trans hBridge8
  have hInt11 : (228336363207663980709751002982461885089704038269281976663652452117022642637712386432034983514836801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (887603180034560304073390086859364491860237042848034128612808239077204701405122454868317263722884297988391906862626653135249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7152628561623659832388425278393230158299295974942201339513661498818126616184053506663616321 : Int) * (51714986797003438886481 : Int) * (887603180034560304073390086859364491860237042848034128612808239077204701405122454868317263722884297988391906862626653135249 : Int) = (369898091628237266192450828326934290292261056459124482049944765263449482681875709472148611178200559990580857856401 : Int) * 228336363207663980709751002982461885089704038269281976663652452117022642637712386432034983514836801 * 3887261615125734848532049 := rfl
  have hBridge15 : (q11EdgeS000G017082P03LogP4 * (q11EdgeS000G017082P03LogY ^ 2)) = N3.frac (369898091628237266192450828326934290292261056459124482049944765263449482681875709472148611178200559990580857856401) (887603180034560304073390086859364491860237042848034128612808239077204701405122454868317263722884297988391906862626653135249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (887603180034560304073390086859364491860237042848034128612808239077204701405122454868317263722884297988391906862626653135249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (887603180034560304073390086859364491860237042848034128612808239077204701405122454868317263722884297988391906862626653135249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (369898091628237266192450828326934290292261056459124482049944765263449482681875709472148611178200559990580857856401 : Int) * 887603180034560304073390086859364491860237042848034128612808239077204701405122454868317263722884297988391906862626653135249 = (369898091628237266192450828326934290292261056459124482049944765263449482681875709472148611178200559990580857856401 : Int) * 887603180034560304073390086859364491860237042848034128612808239077204701405122454868317263722884297988391906862626653135249 := rfl
  have hBridge19 : (q11EdgeS000G017082P03LogP4 * (q11EdgeS000G017082P03LogY ^ 2)) = q11EdgeS000G017082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P03LogY ^ 2) 4 q11EdgeS000G017082P03LogP4 q11EdgeS000G017082P03LogP5 q11EdgeS000G017082P03LogP4_exact hBridge19
theorem q11EdgeS000G017082P03LogP6_exact : (q11EdgeS000G017082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P03LogP6 := by
  have hBridge1 : q11EdgeS000G017082P03LogP6 = N3.frac (19129274924791058491072617092411690039448636552239955545478337091088971905789743661376594412303554629635899147792369674937016760038214881) (3450345771211883294825427886483632751140191515548355506722756981790758462157505087373025721373948856816703678299397696842801285934197904631108095201) := rfl
  have hBridge2 : q11EdgeS000G017082P03LogP5 = N3.frac (369898091628237266192450828326934290292261056459124482049944765263449482681875709472148611178200559990580857856401) (887603180034560304073390086859364491860237042848034128612808239077204701405122454868317263722884297988391906862626653135249) := rfl
  have hBridge3 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hInt4 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge8 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge10 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge9.trans hBridge8
  have hInt11 : (887603180034560304073390086859364491860237042848034128612808239077204701405122454868317263722884297988391906862626653135249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3450345771211883294825427886483632751140191515548355506722756981790758462157505087373025721373948856816703678299397696842801285934197904631108095201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (369898091628237266192450828326934290292261056459124482049944765263449482681875709472148611178200559990580857856401 : Int) * (51714986797003438886481 : Int) * (3450345771211883294825427886483632751140191515548355506722756981790758462157505087373025721373948856816703678299397696842801285934197904631108095201 : Int) = (19129274924791058491072617092411690039448636552239955545478337091088971905789743661376594412303554629635899147792369674937016760038214881 : Int) * 887603180034560304073390086859364491860237042848034128612808239077204701405122454868317263722884297988391906862626653135249 * 3887261615125734848532049 := rfl
  have hBridge15 : (q11EdgeS000G017082P03LogP5 * (q11EdgeS000G017082P03LogY ^ 2)) = N3.frac (19129274924791058491072617092411690039448636552239955545478337091088971905789743661376594412303554629635899147792369674937016760038214881) (3450345771211883294825427886483632751140191515548355506722756981790758462157505087373025721373948856816703678299397696842801285934197904631108095201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3450345771211883294825427886483632751140191515548355506722756981790758462157505087373025721373948856816703678299397696842801285934197904631108095201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3450345771211883294825427886483632751140191515548355506722756981790758462157505087373025721373948856816703678299397696842801285934197904631108095201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19129274924791058491072617092411690039448636552239955545478337091088971905789743661376594412303554629635899147792369674937016760038214881 : Int) * 3450345771211883294825427886483632751140191515548355506722756981790758462157505087373025721373948856816703678299397696842801285934197904631108095201 = (19129274924791058491072617092411690039448636552239955545478337091088971905789743661376594412303554629635899147792369674937016760038214881 : Int) * 3450345771211883294825427886483632751140191515548355506722756981790758462157505087373025721373948856816703678299397696842801285934197904631108095201 := rfl
  have hBridge19 : (q11EdgeS000G017082P03LogP5 * (q11EdgeS000G017082P03LogY ^ 2)) = q11EdgeS000G017082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P03LogY ^ 2) 5 q11EdgeS000G017082P03LogP5 q11EdgeS000G017082P03LogP6 q11EdgeS000G017082P03LogP5_exact hBridge19
def q11EdgeS000G017082P03LogPositive : QI := ⟨((79342116163 : Rat) / 68719476736), ((634736929307 : Rat) / 549755813888)⟩
theorem q11EdgeS000G017082P03LogPositive_exact : logPos q11EdgeS000G017082P03LogArgument q11EdgeS000G017082P03LogK = q11EdgeS000G017082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082P03LogArgument q11EdgeS000G017082P03LogK q11EdgeS000G017082P03LogDown q11EdgeS000G017082P03LogUp q11EdgeS000G017082P03LogY q11EdgeS000G017082P03LogH0 q11EdgeS000G017082P03LogP6 q11EdgeS000G017082P03LogPositive
    q11EdgeS000G017082P03LogDown_exact q11EdgeS000G017082P03LogUp_exact q11EdgeS000G017082P03LogY_exact q11EdgeS000G017082P03LogH0_exact q11EdgeS000G017082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P03LogDown = N3.frac (872102334217) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082P03LogUp = N3.frac (436051167109) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G017082P03LogY = N3.frac (-227409293559) (1971613961993) := rfl
  have hBridge7 : q11EdgeS000G017082P03LogH0 = N3.frac (49036407100320570902638193933730567944904450805496310851179161021894166941576943933116414076373598815599892803959822365123284) (48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695) := rfl
  have hBridge8 : q11EdgeS000G017082P03LogP6 = N3.frac (19129274924791058491072617092411690039448636552239955545478337091088971905789743661376594412303554629635899147792369674937016760038214881) (3450345771211883294825427886483632751140191515548355506722756981790758462157505087373025721373948856816703678299397696842801285934197904631108095201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (872102334217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872102334216 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971613961993 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971613961992 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227409293559 : Int) * 1 < (0 : Int) * 1971613961993 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227409293558 rfl
  have hBridge16 : q11EdgeS000G017082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G017082P03LogY) = N3.frac (227409293559) (1971613961993) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227409293559) (1971613961993))
  have hInt18 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227409293559 : Int) * (49036407100320570902638193933730567944904450805496310851179161021894166941576943933116414076373598815599892803959822365123284 : Int) * (96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135 : Int) = (-11151334697355432671404522651841307717794571591432784565047318990131261036246824445272154670415443579214050731344630881871814574382127756 : Int) * 1971613961993 * 48818174901900816724036454777265047052313037356641877073704453149246258577281735017757449504758636389361554877444465922438695 := rfl
  have hBridge22 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogH0) = N3.frac (-11151334697355432671404522651841307717794571591432784565047318990131261036246824445272154670415443579214050731344630881871814574382127756) (96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11151334697355432671404522651841307717794571591432784565047318990131261036246824445272154670415443579214050731344630881871814574382127756 : Int) * (96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135 : Int) = (-22302669394710865342809045303682615435589143182865569130094637980262522072493648890544309340830887158428101462689261763743629148764255512 : Int) * 1 * 96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogH0)) = N3.frac (-22302669394710865342809045303682615435589143182865569130094637980262522072493648890544309340830887158428101462689261763743629148764255512) (96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3450345771211883294825427886483632751140191515548355506722756981790758462157505087373025721373948856816703678299397696842801285934197904631108095201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6802749896224854343993892790551503421423087582151096462585334039884579847686850364115584878834388209124134204954131989537814550661519193040297794697099039695593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227409293559 : Int) * (19129274924791058491072617092411690039448636552239955545478337091088971905789743661376594412303554629635899147792369674937016760038214881 : Int) * (6802749896224854343993892790551503421423087582151096462585334039884579847686850364115584878834388209124134204954131989537814550661519193040297794697099039695593 : Int) = (4350174896942627467134672361154651051464291280210633689650793134622610135111243508021349448759218136190063710585232922188001449219233467931651251479 : Int) * 1971613961993 * 3450345771211883294825427886483632751140191515548355506722756981790758462157505087373025721373948856816703678299397696842801285934197904631108095201 := rfl
  have hBridge32 : ((-q11EdgeS000G017082P03LogY) * q11EdgeS000G017082P03LogP6) = N3.frac (4350174896942627467134672361154651051464291280210633689650793134622610135111243508021349448759218136190063710585232922188001449219233467931651251479) (6802749896224854343993892790551503421423087582151096462585334039884579847686850364115584878834388209124134204954131989537814550661519193040297794697099039695593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971613961993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227409293559 : Int) * (-227409293559 : Int) * (3887261615125734848532049 : Int) = (51714986797003438886481 : Int) * 1971613961993 * 1971613961993 := rfl
  have hBridge37 : (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) = N3.frac (51714986797003438886481) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G017082P03LogY ^ 2) = (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogY) := pow_two q11EdgeS000G017082P03LogY
  have hBridge39 : (q11EdgeS000G017082P03LogY ^ 2) = N3.frac (51714986797003438886481) (3887261615125734848532049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3887261615125734848532049 - (51714986797003438886481 : Int) * 1) * (3887261615125734848532049 : Int) = (3835546628328731409645568 : Int) * 1 * 3887261615125734848532049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G017082P03LogY ^ 2)) = N3.frac (3835546628328731409645568) (3887261615125734848532049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6802749896224854343993892790551503421423087582151096462585334039884579847686850364115584878834388209124134204954131989537814550661519193040297794697099039695593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3887261615125734848532049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6712248109646436562869010402392750879529626935374045228346505114999194857420237095294419521682752771906608647393535520919798069431753029991024586127289641598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3835546628328731409645568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4350174896942627467134672361154651051464291280210633689650793134622610135111243508021349448759218136190063710585232922188001449219233467931651251479 : Int) * 3887261615125734848532049 * (6712248109646436562869010402392750879529626935374045228346505114999194857420237095294419521682752771906608647393535520919798069431753029991024586127289641598976 : Int) = (4350174896942627467134672361154651051464291280210633689650793134622610135111243508021349448759218136190063710585232922188001449219233467931651251479 : Int) * 6802749896224854343993892790551503421423087582151096462585334039884579847686850364115584878834388209124134204954131989537814550661519193040297794697099039695593 * (3835546628328731409645568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G017082P03LogY) * q11EdgeS000G017082P03LogP6) / ((1 : Rat) - (q11EdgeS000G017082P03LogY ^ 2))) = N3.frac (4350174896942627467134672361154651051464291280210633689650793134622610135111243508021349448759218136190063710585232922188001449219233467931651251479) (6712248109646436562869010402392750879529626935374045228346505114999194857420237095294419521682752771906608647393535520919798069431753029991024586127289641598976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6712248109646436562869010402392750879529626935374045228346505114999194857420237095294419521682752771906608647393535520919798069431753029991024586127289641598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3356124054823218281434505201196375439764813467687022614173252557499597428710118547647209760841376385953304323696767760459899034715876514995512293063644820799488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4350174896942627467134672361154651051464291280210633689650793134622610135111243508021349448759218136190063710585232922188001449219233467931651251479 : Int) * (3356124054823218281434505201196375439764813467687022614173252557499597428710118547647209760841376385953304323696767760459899034715876514995512293063644820799488 : Int) = (4350174896942627467134672361154651051464291280210633689650793134622610135111243508021349448759218136190063710585232922188001449219233467931651251479 : Int) * 1 * 6712248109646436562869010402392750879529626935374045228346505114999194857420237095294419521682752771906608647393535520919798069431753029991024586127289641598976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G017082P03LogY) * q11EdgeS000G017082P03LogP6) / ((1 : Rat) - (q11EdgeS000G017082P03LogY ^ 2)))) = N3.frac (4350174896942627467134672361154651051464291280210633689650793134622610135111243508021349448759218136190063710585232922188001449219233467931651251479) (3356124054823218281434505201196375439764813467687022614173252557499597428710118547647209760841376385953304323696767760459899034715876514995512293063644820799488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G017082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G017082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G017082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G017082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((436051167109 : Int) * 1099511627776 - (872102334217 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G017082P03LogUp - q11EdgeS000G017082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872102334217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872102334217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (872102334217 : Int) = (1 : Int) * 1099511627776 * (872102334217 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G017082P03LogUp - q11EdgeS000G017082P03LogDown) / q11EdgeS000G017082P03LogDown) = N3.frac (1) (872102334217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3356124054823218281434505201196375439764813467687022614173252557499597428710118547647209760841376385953304323696767760459899034715876514995512293063644820799488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22302669394710865342809045303682615435589143182865569130094637980262522072493648890544309340830887158428101462689261763743629148764255512 : Int) * 3356124054823218281434505201196375439764813467687022614173252557499597428710118547647209760841376385953304323696767760459899034715876514995512293063644820799488 - (4350174896942627467134672361154651051464291280210633689650793134622610135111243508021349448759218136190063710585232922188001449219233467931651251479 : Int) * 96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135) * (184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840 : Int) = (-42771464200046083894109678185689747487086334881832219780093553457968654356755310995415978377665328955817513899746081479008749806648290209269660361538850474016753 : Int) * 96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135 * 3356124054823218281434505201196375439764813467687022614173252557499597428710118547647209760841376385953304323696767760459899034715876514995512293063644820799488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P03LogY) * q11EdgeS000G017082P03LogP6) / ((1 : Rat) - (q11EdgeS000G017082P03LogY ^ 2))))) = N3.frac (-42771464200046083894109678185689747487086334881832219780093553457968654356755310995415978377665328955817513899746081479008749806648290209269660361538850474016753) (184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G017082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17603571225669575260057238203601899069506143638876556756928338114021097047715808879909185108783311960929082660991881067780918780267067749476735698556944384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42771464200046083894109678185689747487086334881832219780093553457968654356755310995415978377665328955817513899746081479008749806648290209269660361538850474016753 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840) * (17603571225669575260057238203601899069506143638876556756928338114021097047715808879909185108783311960929082660991881067780918780267067749476735698556944384000000000000000000000 : Int) = (20324726837450759324470140567351296570848668231850580689727332889122014717221470855418802520520810186274448325897610955867024198877442644123309809636389814005133897497355537631 : Int) * 184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P03LogY) * q11EdgeS000G017082P03LogP6) / ((1 : Rat) - (q11EdgeS000G017082P03LogY ^ 2))))) + ((q11EdgeS000G017082P03LogK : Rat) * L2.lo)) = N3.frac (20324726837450759324470140567351296570848668231850580689727332889122014717221470855418802520520810186274448325897610955867024198877442644123309809636389814005133897497355537631) (17603571225669575260057238203601899069506143638876556756928338114021097047715808879909185108783311960929082660991881067780918780267067749476735698556944384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3356124054823218281434505201196375439764813467687022614173252557499597428710118547647209760841376385953304323696767760459899034715876514995512293063644820799488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22302669394710865342809045303682615435589143182865569130094637980262522072493648890544309340830887158428101462689261763743629148764255512 : Int) * 3356124054823218281434505201196375439764813467687022614173252557499597428710118547647209760841376385953304323696767760459899034715876514995512293063644820799488 + (4350174896942627467134672361154651051464291280210633689650793134622610135111243508021349448759218136190063710585232922188001449219233467931651251479 : Int) * 96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135) * (184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840 : Int) = (-42771464199567564655445989164304933527359323266171147739270383752107067111946823880553741591782980516453999904765174470844374185207610049855544680066368836354063 : Int) * 96250595235603903368000069518769111759486473517616507010906909751112862015186200958553933227967810798813199407673177008171228889602519135 * 3356124054823218281434505201196375439764813467687022614173252557499597428710118547647209760841376385953304323696767760459899034715876514995512293063644820799488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P03LogY) * q11EdgeS000G017082P03LogP6) / ((1 : Rat) - (q11EdgeS000G017082P03LogY ^ 2))))) = N3.frac (-42771464199567564655445989164304933527359323266171147739270383752107067111946823880553741591782980516453999904765174470844374185207610049855544680066368836354063) (184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872102334217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42771464199567564655445989164304933527359323266171147739270383752107067111946823880553741591782980516453999904765174470844374185207610049855544680066368836354063 : Int) * 872102334217 + (1 : Int) * 184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840) * (184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840 : Int) = (-42771464199355907358162173648259875196986797292061982467455966867636487966893919820670126672887634343184859701285305887385003757453874598796870394434860761366543 : Int) * 184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840 * 872102334217 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P03LogY) * q11EdgeS000G017082P03LogP6) / ((1 : Rat) - (q11EdgeS000G017082P03LogY ^ 2))))) + ((q11EdgeS000G017082P03LogUp - q11EdgeS000G017082P03LogDown) / q11EdgeS000G017082P03LogDown)) = N3.frac (-42771464199355907358162173648259875196986797292061982467455966867636487966893919820670126672887634343184859701285305887385003757453874598796870394434860761366543) (184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G017082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17603571225669575260057238203601899069506143638876556756928338114021097047715808879909185108783311960929082660991881067780918780267067749476735698556944384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42771464199355907358162173648259875196986797292061982467455966867636487966893919820670126672887634343184859701285305887385003757453874598796870394434860761366543 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840) * (17603571225669575260057238203601899069506143638876556756928338114021097047715808879909185108783311960929082660991881067780918780267067749476735698556944384000000000000000000000 : Int) = (20324726837516579688117284711739536078624674278327120169079493921968249885432496947573382390929422213716793684951539998118478506891459755341130822221337030925959507871520207649 : Int) * 184586823015277005478897786065800649187064740722786243779528890662477858579056520120596536846275701227431737803322226825294446909373208324753176118500465143971840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P03LogY) * q11EdgeS000G017082P03LogP6) / ((1 : Rat) - (q11EdgeS000G017082P03LogY ^ 2))))) + ((q11EdgeS000G017082P03LogUp - q11EdgeS000G017082P03LogDown) / q11EdgeS000G017082P03LogDown)) + ((q11EdgeS000G017082P03LogK : Rat) * L2.hi)) = N3.frac (20324726837516579688117284711739536078624674278327120169079493921968249885432496947573382390929422213716793684951539998118478506891459755341130822221337030925959507871520207649) (17603571225669575260057238203601899069506143638876556756928338114021097047715808879909185108783311960929082660991881067780918780267067749476735698556944384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17603571225669575260057238203601899069506143638876556756928338114021097047715808879909185108783311960929082660991881067780918780267067749476735698556944384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269473858608 : Int) * 17603571225669575260057238203601899069506143638876556756928338114021097047715808879909185108783311960929082660991881067780918780267067749476735698556944384000000000000000000000 ≤ (20324726837450759324470140567351296570848668231850580689727332889122014717221470855418802520520810186274448325897610955867024198877442644123309809636389814005133897497355537631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16521299282057162649663117755417163157295118562200463170331789327782768758287000866442383994498949588928734718856922327831928890111509082791130510314996186152519836068432838656 rfl
  have hInt115 : (20324726837450759324470140567351296570848668231850580689727332889122014717221470855418802520520810186274448325897610955867024198877442644123309809636389814005133897497355537631 : Int) * 1099511627776 < ((1269473858608 : Int)+1) * 17603571225669575260057238203601899069506143638876556756928338114021097047715808879909185108783311960929082660991881067780918780267067749476735698556944384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1082271943612412610394120448184735912211025076676093586596548786238328289428808013466801114284362372000347942134958739948989890155558666685605188241948197847480163931567161343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P03LogY) * q11EdgeS000G017082P03LogP6) / ((1 : Rat) - (q11EdgeS000G017082P03LogY ^ 2))))) + ((q11EdgeS000G017082P03LogK : Rat) * L2.lo))) = N3.frac (1269473858608) 1099511627776 := root129_rdn_cert (1269473858608 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17603571225669575260057238203601899069506143638876556756928338114021097047715808879909185108783311960929082660991881067780918780267067749476735698556944384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269473858614 : Int)-1) * 17603571225669575260057238203601899069506143638876556756928338114021097047715808879909185108783311960929082660991881067780918780267067749476735698556944384000000000000000000000 < (20324726837516579688117284711739536078624674278327120169079493921968249885432496947573382390929422213716793684951539998118478506891459755341130822221337030925959507871520207649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873698328189000639396923643157085567202632705839798553731530870679751975798252793272602992567117508828022028194723096706970768599781582499347969188211642479068583829516058623 rfl
  have hInt119 : (20324726837516579688117284711739536078624674278327120169079493921968249885432496947573382390929422213716793684951539998118478506891459755341130822221337030925959507871520207649 : Int) * 1099511627776 ≤ (1269473858614 : Int) * 17603571225669575260057238203601899069506143638876556756928338114021097047715808879909185108783311960929082660991881067780918780267067749476735698556944384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16729872897480574620660314560444813502303510933036758203196807243341345071917556086636582116216194452101060632797157971073948011667286166977387729368732741520931416170483941376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P03LogY) * q11EdgeS000G017082P03LogP6) / ((1 : Rat) - (q11EdgeS000G017082P03LogY ^ 2))))) + ((q11EdgeS000G017082P03LogUp - q11EdgeS000G017082P03LogDown) / q11EdgeS000G017082P03LogDown)) + ((q11EdgeS000G017082P03LogK : Rat) * L2.hi))) = N3.frac (1269473858614) 1099511627776 := root129_rup_cert (1269473858614 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G017082P03LogPositive.lo = N3.frac (79342116163) (68719476736) := rfl
  have hBridge122 : q11EdgeS000G017082P03LogPositive.hi = N3.frac (634736929307) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269473858608 : Int) * 68719476736 = (79342116163 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P03LogY) * q11EdgeS000G017082P03LogP6) / ((1 : Rat) - (q11EdgeS000G017082P03LogY ^ 2))))) + ((q11EdgeS000G017082P03LogK : Rat) * L2.lo))) = q11EdgeS000G017082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269473858614 : Int) * 549755813888 = (634736929307 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G017082P03LogY * q11EdgeS000G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P03LogY) * q11EdgeS000G017082P03LogP6) / ((1 : Rat) - (q11EdgeS000G017082P03LogY ^ 2))))) + ((q11EdgeS000G017082P03LogUp - q11EdgeS000G017082P03LogDown) / q11EdgeS000G017082P03LogDown)) + ((q11EdgeS000G017082P03LogK : Rat) * L2.hi))) = q11EdgeS000G017082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G017082P03LogValue : QI := ⟨((79342116163 : Rat) / 68719476736), ((634736929307 : Rat) / 549755813888)⟩
theorem q11EdgeS000G017082P03LogValue_exact : logI q11EdgeS000G017082P03LogArgument = q11EdgeS000G017082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082P03LogArgument q11EdgeS000G017082P03LogK q11EdgeS000G017082P03LogPositive q11EdgeS000G017082P03LogValue q11EdgeS000G017082P03LogK_exact q11EdgeS000G017082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P03LogArgument = N3.frac (309944651076257754957651289210441950155281) (97691444700448718036487940044970501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97691444700448718036487940044970501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97691444700448718036487940044970501562499 rfl
  have hInt7 : (0 : Int) * 97691444700448718036487940044970501562500 < (309944651076257754957651289210441950155281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309944651076257754957651289210441950155280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P03LogPositive.lo = N3.frac (79342116163) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G017082P03LogPositive.hi = N3.frac (634736929307) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G017082P03LogValue.lo = N3.frac (79342116163) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G017082P03LogValue.hi = N3.frac (634736929307) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79342116163 : Int) * 68719476736 = (79342116163 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G017082P03LogPositive.lo = q11EdgeS000G017082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (634736929307 : Int) * 549755813888 = (634736929307 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G017082P03LogPositive.hi = q11EdgeS000G017082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082P03AtanMagnitude : Rat := ((556643851241469933591 : Rat) / 9605933131250000000)
def q11EdgeS000G017082P03AtanReduced : Rat := ((9605933131250000000 : Rat) / 556643851241469933591)
def q11EdgeS000G017082P03AtanRatio : Rat := ((9605933131250000000 : Rat) / 556643851241469933591)
def q11EdgeS000G017082P03AtanDown : Rat := ((4743533567 : Rat) / 274877906944)
def q11EdgeS000G017082P03AtanUp : Rat := ((18974134269 : Rat) / 1099511627776)
def q11EdgeS000G017082P03AtanIndex : Nat := 0
theorem q11EdgeS000G017082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082P03AtanArgument = q11EdgeS000G017082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082P03AtanArgument = N3.frac (556643851241469933591) (9605933131250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9605933131250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9605933131249999999 rfl
  have hInt5 : (0 : Int) * 9605933131250000000 ≤ (556643851241469933591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556643851241469933591 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082P03AtanMagnitude = N3.frac (556643851241469933591) (9605933131250000000) := rfl
  have hInt8 : (9605933131250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9605933131250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556643851241469933591 : Int) * 9605933131250000000 = (556643851241469933591 : Int) * 9605933131250000000 := rfl
  have hBridge11 : q11EdgeS000G017082P03AtanArgument = q11EdgeS000G017082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082P03AtanMagnitude = q11EdgeS000G017082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G017082P03AtanMagnitude = N3.frac (556643851241469933591) (9605933131250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9605933131250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9605933131249999999 rfl
  have hInt5 : (1 : Int) * 9605933131250000000 < (556643851241469933591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547037918110219933590 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9605933131250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (556643851241469933591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556643851241469933591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9605933131250000000 * (556643851241469933591 : Int) = (9605933131250000000 : Int) * 1 * (556643851241469933591 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082P03AtanMagnitude) = N3.frac (9605933131250000000) (556643851241469933591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082P03AtanReduced = N3.frac (9605933131250000000) (556643851241469933591) := rfl
  have hInt14 : (556643851241469933591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (556643851241469933591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9605933131250000000 : Int) * 556643851241469933591 = (9605933131250000000 : Int) * 556643851241469933591 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082P03AtanMagnitude) = q11EdgeS000G017082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082P03AtanIndex_exact : atIdx q11EdgeS000G017082P03AtanReduced = q11EdgeS000G017082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G017082P03AtanReduced = N3.frac (9605933131250000000) (556643851241469933591) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (556643851241469933591 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556643851241469933590 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9605933131250000000 : Int) * 8 < (1 : Int) * 556643851241469933591 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479796386191469933590 rfl
  have hBridge13 : q11EdgeS000G017082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082P03AtanIndex]
theorem q11EdgeS000G017082P03AtanRatio_exact : (q11EdgeS000G017082P03AtanReduced - (q11EdgeS000G017082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082P03AtanReduced * ((q11EdgeS000G017082P03AtanIndex : Rat) / 4)) = q11EdgeS000G017082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G017082P03AtanReduced = N3.frac (9605933131250000000) (556643851241469933591) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (556643851241469933591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556643851241469933591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9605933131250000000 : Int) * 1 - (0 : Int) * 556643851241469933591) * (556643851241469933591 : Int) = (9605933131250000000 : Int) * 556643851241469933591 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082P03AtanReduced - ((q11EdgeS000G017082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (9605933131250000000) (556643851241469933591) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (556643851241469933591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9605933131250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 556643851241469933591 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082P03AtanReduced * ((q11EdgeS000G017082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082P03AtanReduced * ((q11EdgeS000G017082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (556643851241469933591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556643851241469933591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9605933131250000000 : Int) * 1 * (556643851241469933591 : Int) = (9605933131250000000 : Int) * 556643851241469933591 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P03AtanReduced - ((q11EdgeS000G017082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P03AtanReduced * ((q11EdgeS000G017082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9605933131250000000) (556643851241469933591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082P03AtanRatio = N3.frac (9605933131250000000) (556643851241469933591) := rfl
  have hInt35 : (556643851241469933591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (556643851241469933591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9605933131250000000 : Int) * 556643851241469933591 = (9605933131250000000 : Int) * 556643851241469933591 := rfl
  have hBridge38 : ((q11EdgeS000G017082P03AtanReduced - ((q11EdgeS000G017082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P03AtanReduced * ((q11EdgeS000G017082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082P03AtanDown_exact : rdn q11EdgeS000G017082P03AtanRatio = q11EdgeS000G017082P03AtanDown := by
  have hBridge1 : q11EdgeS000G017082P03AtanRatio = N3.frac (9605933131250000000) (556643851241469933591) := rfl
  have hInt2 : 0 < (556643851241469933591 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18974134268 : Int) * 556643851241469933591 ≤ (9605933131250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535827143959322603612 rfl
  have hInt4 : (9605933131250000000 : Int) * 1099511627776 < ((18974134268 : Int)+1) * 556643851241469933591 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20816707282147329978 rfl
  have hBridge5 : (rdn q11EdgeS000G017082P03AtanRatio) = N3.frac (18974134268) 1099511627776 := root129_rdn_cert (18974134268 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18974134268 : Int) * 274877906944 = (4743533567 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082P03AtanRatio) = q11EdgeS000G017082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082P03AtanUp_exact : rup q11EdgeS000G017082P03AtanRatio = q11EdgeS000G017082P03AtanUp := by
  have hBridge1 : q11EdgeS000G017082P03AtanRatio = N3.frac (9605933131250000000) (556643851241469933591) := rfl
  have hInt2 : 0 < (556643851241469933591 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18974134269 : Int)-1) * 556643851241469933591 < (9605933131250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535827143959322603611 rfl
  have hInt4 : (9605933131250000000 : Int) * 1099511627776 ≤ (18974134269 : Int) * 556643851241469933591 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20816707282147329979 rfl
  have hBridge5 : (rup q11EdgeS000G017082P03AtanRatio) = N3.frac (18974134269) 1099511627776 := root129_rup_cert (18974134269 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P03AtanUp = N3.frac (18974134269) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18974134269 : Int) * 1099511627776 = (18974134269 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082P03AtanRatio) = q11EdgeS000G017082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082P03AtanH0 : Rat := ((8532150076853033003334973993237602781189126578431928041049665789130933819080427126582313438065207831011809520359118533 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G017082P03AtanH1 : Rat := ((37637699973590093822473270951736331023885038586884541534943304030011591357475163910327308853563 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G017082P03AtanH2 : Rat := ((298868316346434837338271583794620579073615035215273843366647150232250053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G017082P03AtanH3 : Rat := ((565059207747543394745727910974646353788768505919 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G017082P03AtanH4 : Rat := ((830933990988746255919095 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G017082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P03AtanP1 : Rat := ((22501110701255743489 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G017082P03AtanP2 : Rat := ((506299982790165736515163356310165893121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G017082P03AtanP3 : Rat := ((11392311960805397015544285585778392230937867379496565639169 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G017082P03AtanP4 : Rat := ((256339672573322120973649791216343717671850685768859545042106229407547595120641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G017082P03AtanP5 : Rat := ((5767927349695971785593226863703168706469991568208503972978498761700950981753191215989053105256449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G017082P03AtanP6 : Rat := ((129784771812309709706115605529685209641652231036144392663041737615344400092702767389682021584004356970105317507010561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G017082P03AtanH6_exact : hsum (-q11EdgeS000G017082P03AtanDown ^ 2) 6 0 = q11EdgeS000G017082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4743533567 : Int) * (4743533567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03AtanDown ^ 2) = (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) := pow_two q11EdgeS000G017082P03AtanDown
  have hBridge8 : (q11EdgeS000G017082P03AtanDown ^ 2) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P03AtanDown ^ 2)) = N3.frac (-22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082P03AtanH5_exact : hsum (-q11EdgeS000G017082P03AtanDown ^ 2) 5 1 = q11EdgeS000G017082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4743533567 : Int) * (4743533567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03AtanDown ^ 2) = (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) := pow_two q11EdgeS000G017082P03AtanDown
  have hBridge8 : (q11EdgeS000G017082P03AtanDown ^ 2) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P03AtanDown ^ 2)) = N3.frac (-22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-22501110701255743489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH6)) = q11EdgeS000G017082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P03AtanDown ^ 2) 5 0 q11EdgeS000G017082P03AtanH6 q11EdgeS000G017082P03AtanH5 q11EdgeS000G017082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3f44abfb27993787 : q11EdgeS000G017082P03AtanH4 = N3.frac (830933990988746255919095) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanH4_exact : hsum (-q11EdgeS000G017082P03AtanDown ^ 2) 4 2 = q11EdgeS000G017082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4743533567 : Int) * (4743533567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03AtanDown ^ 2) = (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) := pow_two q11EdgeS000G017082P03AtanDown
  have hBridge8 : (q11EdgeS000G017082P03AtanDown ^ 2) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P03AtanDown ^ 2)) = N3.frac (-22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P03AtanH4 = N3.frac (830933990988746255919095) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3f44abfb27993787
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22501110701255743489 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-22501110701255743489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH5) = N3.frac (-22501110701255743489) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-22501110701255743489 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830933990988746255919095 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH5)) = N3.frac (830933990988746255919095) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830933990988746255919095 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830933990988746255919095 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH5)) = q11EdgeS000G017082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P03AtanDown ^ 2) 4 1 q11EdgeS000G017082P03AtanH5 q11EdgeS000G017082P03AtanH4 q11EdgeS000G017082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_45ff3293b5a9c6d5 : q11EdgeS000G017082P03AtanH3 = N3.frac (565059207747543394745727910974646353788768505919) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanH3_exact : hsum (-q11EdgeS000G017082P03AtanDown ^ 2) 3 3 = q11EdgeS000G017082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4743533567 : Int) * (4743533567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03AtanDown ^ 2) = (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) := pow_two q11EdgeS000G017082P03AtanDown
  have hBridge8 : (q11EdgeS000G017082P03AtanDown ^ 2) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P03AtanDown ^ 2)) = N3.frac (-22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P03AtanH3 = N3.frac (565059207747543394745727910974646353788768505919) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_45ff3293b5a9c6d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P03AtanH4 = N3.frac (830933990988746255919095) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3f44abfb27993787
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-22501110701255743489 : Int) * (830933990988746255919095 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-18696937716674021907618989621960031257022455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH4) = N3.frac (-18696937716674021907618989621960031257022455) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-18696937716674021907618989621960031257022455 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565059207747543394745727910974646353788768505919 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH4)) = N3.frac (565059207747543394745727910974646353788768505919) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565059207747543394745727910974646353788768505919 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565059207747543394745727910974646353788768505919 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH4)) = q11EdgeS000G017082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P03AtanDown ^ 2) 3 2 q11EdgeS000G017082P03AtanH4 q11EdgeS000G017082P03AtanH3 q11EdgeS000G017082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cee12d7152e9487f : q11EdgeS000G017082P03AtanH2 = N3.frac (298868316346434837338271583794620579073615035215273843366647150232250053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanH2_exact : hsum (-q11EdgeS000G017082P03AtanDown ^ 2) 2 4 = q11EdgeS000G017082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4743533567 : Int) * (4743533567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03AtanDown ^ 2) = (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) := pow_two q11EdgeS000G017082P03AtanDown
  have hBridge8 : (q11EdgeS000G017082P03AtanDown ^ 2) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P03AtanDown ^ 2)) = N3.frac (-22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P03AtanH2 = N3.frac (298868316346434837338271583794620579073615035215273843366647150232250053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cee12d7152e9487f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P03AtanH3 = N3.frac (565059207747543394745727910974646353788768505919) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_45ff3293b5a9c6d5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-22501110701255743489 : Int) * (565059207747543394745727910974646353788768505919 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-12714459786291340999255898050617167134724428371204860765936042211391 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH3) = N3.frac (-12714459786291340999255898050617167134724428371204860765936042211391) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-12714459786291340999255898050617167134724428371204860765936042211391 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298868316346434837338271583794620579073615035215273843366647150232250053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH3)) = N3.frac (298868316346434837338271583794620579073615035215273843366647150232250053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298868316346434837338271583794620579073615035215273843366647150232250053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298868316346434837338271583794620579073615035215273843366647150232250053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH3)) = q11EdgeS000G017082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P03AtanDown ^ 2) 2 3 q11EdgeS000G017082P03AtanH3 q11EdgeS000G017082P03AtanH2 q11EdgeS000G017082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_30c6e9818fea4507 : q11EdgeS000G017082P03AtanH1 = N3.frac (37637699973590093822473270951736331023885038586884541534943304030011591357475163910327308853563) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanH1_exact : hsum (-q11EdgeS000G017082P03AtanDown ^ 2) 1 5 = q11EdgeS000G017082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4743533567 : Int) * (4743533567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03AtanDown ^ 2) = (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) := pow_two q11EdgeS000G017082P03AtanDown
  have hBridge8 : (q11EdgeS000G017082P03AtanDown ^ 2) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P03AtanDown ^ 2)) = N3.frac (-22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P03AtanH1 = N3.frac (37637699973590093822473270951736331023885038586884541534943304030011591357475163910327308853563) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_30c6e9818fea4507
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P03AtanH2 = N3.frac (298868316346434837338271583794620579073615035215273843366647150232250053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cee12d7152e9487f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-22501110701255743489 : Int) * (298868316346434837338271583794620579073615035215273843366647150232250053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-6724869071209051767605370068977392346097328061960376812571474057375062151298419941874654917 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH2) = N3.frac (-6724869071209051767605370068977392346097328061960376812571474057375062151298419941874654917) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-6724869071209051767605370068977392346097328061960376812571474057375062151298419941874654917 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37637699973590093822473270951736331023885038586884541534943304030011591357475163910327308853563 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH2)) = N3.frac (37637699973590093822473270951736331023885038586884541534943304030011591357475163910327308853563) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37637699973590093822473270951736331023885038586884541534943304030011591357475163910327308853563 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37637699973590093822473270951736331023885038586884541534943304030011591357475163910327308853563 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH2)) = q11EdgeS000G017082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P03AtanDown ^ 2) 1 4 q11EdgeS000G017082P03AtanH2 q11EdgeS000G017082P03AtanH1 q11EdgeS000G017082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4981e8246f1c7c1a : q11EdgeS000G017082P03AtanH0 = N3.frac (8532150076853033003334973993237602781189126578431928041049665789130933819080427126582313438065207831011809520359118533) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanH0_exact : hsum (-q11EdgeS000G017082P03AtanDown ^ 2) 0 6 = q11EdgeS000G017082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4743533567 : Int) * (4743533567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P03AtanDown ^ 2) = (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) := pow_two q11EdgeS000G017082P03AtanDown
  have hBridge8 : (q11EdgeS000G017082P03AtanDown ^ 2) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P03AtanDown ^ 2)) = N3.frac (-22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P03AtanH0 = N3.frac (8532150076853033003334973993237602781189126578431928041049665789130933819080427126582313438065207831011809520359118533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4981e8246f1c7c1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P03AtanH1 = N3.frac (37637699973590093822473270951736331023885038586884541534943304030011591357475163910327308853563) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_30c6e9818fea4507
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-22501110701255743489 : Int) * (37637699973590093822473270951736331023885038586884541534943304030011591357475163910327308853563 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-846890053646401074205628449748583473454457328245252977886501226030302059437546452088597758306712450375853791701307 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH1) = N3.frac (-846890053646401074205628449748583473454457328245252977886501226030302059437546452088597758306712450375853791701307) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-846890053646401074205628449748583473454457328245252977886501226030302059437546452088597758306712450375853791701307 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532150076853033003334973993237602781189126578431928041049665789130933819080427126582313438065207831011809520359118533 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH1)) = N3.frac (8532150076853033003334973993237602781189126578431928041049665789130933819080427126582313438065207831011809520359118533) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532150076853033003334973993237602781189126578431928041049665789130933819080427126582313438065207831011809520359118533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532150076853033003334973993237602781189126578431928041049665789130933819080427126582313438065207831011809520359118533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P03AtanDown ^ 2)) * q11EdgeS000G017082P03AtanH1)) = q11EdgeS000G017082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P03AtanDown ^ 2) 0 5 q11EdgeS000G017082P03AtanH1 q11EdgeS000G017082P03AtanH0 q11EdgeS000G017082P03AtanH1_exact hBridge33
theorem q11EdgeS000G017082P03AtanP0_exact : (q11EdgeS000G017082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G017082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7caf7e8d012ff1b1 : q11EdgeS000G017082P03AtanP1 = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanP1_exact : (q11EdgeS000G017082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G017082P03AtanP1 = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7caf7e8d012ff1b1
  have hBridge2 : q11EdgeS000G017082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4743533567 : Int) * (4743533567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P03AtanDown ^ 2) = (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) := pow_two q11EdgeS000G017082P03AtanDown
  have hBridge10 : (q11EdgeS000G017082P03AtanDown ^ 2) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (22501110701255743489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P03AtanP0 * (q11EdgeS000G017082P03AtanDown ^ 2)) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22501110701255743489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (22501110701255743489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P03AtanP0 * (q11EdgeS000G017082P03AtanDown ^ 2)) = q11EdgeS000G017082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P03AtanDown ^ 2) 0 q11EdgeS000G017082P03AtanP0 q11EdgeS000G017082P03AtanP1 q11EdgeS000G017082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_40819a30c61303bf : q11EdgeS000G017082P03AtanP2 = N3.frac (506299982790165736515163356310165893121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanP2_exact : (q11EdgeS000G017082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G017082P03AtanP2 = N3.frac (506299982790165736515163356310165893121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_40819a30c61303bf
  have hBridge2 : q11EdgeS000G017082P03AtanP1 = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7caf7e8d012ff1b1
  have hBridge3 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4743533567 : Int) * (4743533567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P03AtanDown ^ 2) = (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) := pow_two q11EdgeS000G017082P03AtanDown
  have hBridge10 : (q11EdgeS000G017082P03AtanDown ^ 2) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22501110701255743489 : Int) * (22501110701255743489 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (506299982790165736515163356310165893121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P03AtanP1 * (q11EdgeS000G017082P03AtanDown ^ 2)) = N3.frac (506299982790165736515163356310165893121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (506299982790165736515163356310165893121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (506299982790165736515163356310165893121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P03AtanP1 * (q11EdgeS000G017082P03AtanDown ^ 2)) = q11EdgeS000G017082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P03AtanDown ^ 2) 1 q11EdgeS000G017082P03AtanP1 q11EdgeS000G017082P03AtanP2 q11EdgeS000G017082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6e5cebb8e11874c1 : q11EdgeS000G017082P03AtanP3 = N3.frac (11392311960805397015544285585778392230937867379496565639169) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanP3_exact : (q11EdgeS000G017082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G017082P03AtanP3 = N3.frac (11392311960805397015544285585778392230937867379496565639169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6e5cebb8e11874c1
  have hBridge2 : q11EdgeS000G017082P03AtanP2 = N3.frac (506299982790165736515163356310165893121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_40819a30c61303bf
  have hBridge3 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4743533567 : Int) * (4743533567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P03AtanDown ^ 2) = (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) := pow_two q11EdgeS000G017082P03AtanDown
  have hBridge10 : (q11EdgeS000G017082P03AtanDown ^ 2) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (506299982790165736515163356310165893121 : Int) * (22501110701255743489 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (11392311960805397015544285585778392230937867379496565639169 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P03AtanP2 * (q11EdgeS000G017082P03AtanDown ^ 2)) = N3.frac (11392311960805397015544285585778392230937867379496565639169) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11392311960805397015544285585778392230937867379496565639169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (11392311960805397015544285585778392230937867379496565639169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P03AtanP2 * (q11EdgeS000G017082P03AtanDown ^ 2)) = q11EdgeS000G017082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P03AtanDown ^ 2) 2 q11EdgeS000G017082P03AtanP2 q11EdgeS000G017082P03AtanP3 q11EdgeS000G017082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5bf31322be5a614b : q11EdgeS000G017082P03AtanP4 = N3.frac (256339672573322120973649791216343717671850685768859545042106229407547595120641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanP4_exact : (q11EdgeS000G017082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G017082P03AtanP4 = N3.frac (256339672573322120973649791216343717671850685768859545042106229407547595120641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5bf31322be5a614b
  have hBridge2 : q11EdgeS000G017082P03AtanP3 = N3.frac (11392311960805397015544285585778392230937867379496565639169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6e5cebb8e11874c1
  have hBridge3 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4743533567 : Int) * (4743533567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P03AtanDown ^ 2) = (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) := pow_two q11EdgeS000G017082P03AtanDown
  have hBridge10 : (q11EdgeS000G017082P03AtanDown ^ 2) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11392311960805397015544285585778392230937867379496565639169 : Int) * (22501110701255743489 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (256339672573322120973649791216343717671850685768859545042106229407547595120641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P03AtanP3 * (q11EdgeS000G017082P03AtanDown ^ 2)) = N3.frac (256339672573322120973649791216343717671850685768859545042106229407547595120641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256339672573322120973649791216343717671850685768859545042106229407547595120641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (256339672573322120973649791216343717671850685768859545042106229407547595120641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P03AtanP3 * (q11EdgeS000G017082P03AtanDown ^ 2)) = q11EdgeS000G017082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P03AtanDown ^ 2) 3 q11EdgeS000G017082P03AtanP3 q11EdgeS000G017082P03AtanP4 q11EdgeS000G017082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_563f8ec628194e55 : q11EdgeS000G017082P03AtanP5 = N3.frac (5767927349695971785593226863703168706469991568208503972978498761700950981753191215989053105256449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanP5_exact : (q11EdgeS000G017082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G017082P03AtanP5 = N3.frac (5767927349695971785593226863703168706469991568208503972978498761700950981753191215989053105256449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_563f8ec628194e55
  have hBridge2 : q11EdgeS000G017082P03AtanP4 = N3.frac (256339672573322120973649791216343717671850685768859545042106229407547595120641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5bf31322be5a614b
  have hBridge3 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4743533567 : Int) * (4743533567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P03AtanDown ^ 2) = (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) := pow_two q11EdgeS000G017082P03AtanDown
  have hBridge10 : (q11EdgeS000G017082P03AtanDown ^ 2) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (256339672573322120973649791216343717671850685768859545042106229407547595120641 : Int) * (22501110701255743489 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (5767927349695971785593226863703168706469991568208503972978498761700950981753191215989053105256449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P03AtanP4 * (q11EdgeS000G017082P03AtanDown ^ 2)) = N3.frac (5767927349695971785593226863703168706469991568208503972978498761700950981753191215989053105256449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5767927349695971785593226863703168706469991568208503972978498761700950981753191215989053105256449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (5767927349695971785593226863703168706469991568208503972978498761700950981753191215989053105256449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P03AtanP4 * (q11EdgeS000G017082P03AtanDown ^ 2)) = q11EdgeS000G017082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P03AtanDown ^ 2) 4 q11EdgeS000G017082P03AtanP4 q11EdgeS000G017082P03AtanP5 q11EdgeS000G017082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3de2da2a5ee03e37 : q11EdgeS000G017082P03AtanP6 = N3.frac (129784771812309709706115605529685209641652231036144392663041737615344400092702767389682021584004356970105317507010561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanP6_exact : (q11EdgeS000G017082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G017082P03AtanP6 = N3.frac (129784771812309709706115605529685209641652231036144392663041737615344400092702767389682021584004356970105317507010561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3de2da2a5ee03e37
  have hBridge2 : q11EdgeS000G017082P03AtanP5 = N3.frac (5767927349695971785593226863703168706469991568208503972978498761700950981753191215989053105256449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_563f8ec628194e55
  have hBridge3 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4743533567 : Int) * (4743533567 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (22501110701255743489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P03AtanDown ^ 2) = (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanDown) := pow_two q11EdgeS000G017082P03AtanDown
  have hBridge10 : (q11EdgeS000G017082P03AtanDown ^ 2) = N3.frac (22501110701255743489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5767927349695971785593226863703168706469991568208503972978498761700950981753191215989053105256449 : Int) * (22501110701255743489 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (129784771812309709706115605529685209641652231036144392663041737615344400092702767389682021584004356970105317507010561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P03AtanP5 * (q11EdgeS000G017082P03AtanDown ^ 2)) = N3.frac (129784771812309709706115605529685209641652231036144392663041737615344400092702767389682021584004356970105317507010561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129784771812309709706115605529685209641652231036144392663041737615344400092702767389682021584004356970105317507010561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (129784771812309709706115605529685209641652231036144392663041737615344400092702767389682021584004356970105317507010561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P03AtanP5 * (q11EdgeS000G017082P03AtanDown ^ 2)) = q11EdgeS000G017082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P03AtanDown ^ 2) 5 q11EdgeS000G017082P03AtanP5 q11EdgeS000G017082P03AtanP6 q11EdgeS000G017082P03AtanP5_exact hBridge19
def q11EdgeS000G017082P03AtanSeries : QI := ⟨((39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593 : Rat) / (45045 * 2 ^ 494)), ((39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G017082P03AtanShifted : QI := ⟨((39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593 : Rat) / (45045 * 2 ^ 494)), ((39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G017082P03AtanPositive : QI := ⟨((68268018436312442042684205782889487889732234233323308974815153760915150946234775259230391602848166598992797497001004238867354865129698873131906753818832436035528539813 : Rat) / (859165191650390625 * 2 ^ 494)), ((68268018436352408412942939674121580227181810938999184651360202819411138776761154208480116938445124529591114627998329436274025368797539202550513243648541726793433760091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G017082P03AtanValue : QI := ⟨((854068287535 : Rat) / 549755813888), ((53379267971 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_7cadd3f98430e8e2 : q11EdgeS000G017082P03AtanSeries.lo = N3.frac (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5204cd4b7ba1cdcc : q11EdgeS000G017082P03AtanSeries.hi = N3.frac (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanSeries_exact : atser q11EdgeS000G017082P03AtanRatio = q11EdgeS000G017082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082P03AtanRatio q11EdgeS000G017082P03AtanDown q11EdgeS000G017082P03AtanUp q11EdgeS000G017082P03AtanH0 q11EdgeS000G017082P03AtanP6 q11EdgeS000G017082P03AtanSeries
    q11EdgeS000G017082P03AtanDown_exact q11EdgeS000G017082P03AtanUp_exact q11EdgeS000G017082P03AtanH0_exact q11EdgeS000G017082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P03AtanDown = N3.frac (4743533567) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G017082P03AtanUp = N3.frac (18974134269) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G017082P03AtanH0 = N3.frac (8532150076853033003334973993237602781189126578431928041049665789130933819080427126582313438065207831011809520359118533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4981e8246f1c7c1a
  have hBridge7 : q11EdgeS000G017082P03AtanP6 = N3.frac (129784771812309709706115605529685209641652231036144392663041737615344400092702767389682021584004356970105317507010561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3de2da2a5ee03e37
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (4743533567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4743533567 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4743533567 : Int) * (8532150076853033003334973993237602781189126578431928041049665789130933819080427126582313438065207831011809520359118533 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (40472540288233991777078272081994599799183178100203708887247643584874128328863511147640561781977488881235782033233648655817297211 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanH0) = N3.frac (40472540288233991777078272081994599799183178100203708887247643584874128328863511147640561781977488881235782033233648655817297211) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4743533567 : Int) * (129784771812309709706115605529685209641652231036144392663041737615344400092702767389682021584004356970105317507010561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (615638421577126531790985080012592606878609399260390116855967002700392696105213488866749638840143177561944989119697353927001087 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanP6) = N3.frac (615638421577126531790985080012592606878609399260390116855967002700392696105213488866749638840143177561944989119697353927001087) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (615638421577126531790985080012592606878609399260390116855967002700392696105213488866749638840143177561944989119697353927001087 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (615638421577126531790985080012592606878609399260390116855967002700392696105213488866749638840143177561944989119697353927001087 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanP6) / (13 : Rat)) = N3.frac (615638421577126531790985080012592606878609399260390116855967002700392696105213488866749638840143177561944989119697353927001087) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((40472540288233991777078272081994599799183178100203708887247643584874128328863511147640561781977488881235782033233648655817297211 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (615638421577126531790985080012592606878609399260390116855967002700392696105213488866749638840143177561944989119697353927001087 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanH0) - ((q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanP6) / (13 : Rat))) = N3.frac (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((40472540288233991777078272081994599799183178100203708887247643584874128328863511147640561781977488881235782033233648655817297211 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (615638421577126531790985080012592606878609399260390116855967002700392696105213488866749638840143177561944989119697353927001087 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (39754242888619495119297340761385291602746344492804997485278999552703861945991966718039971455502832028237977943514483904581267523630155395358750937552503 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanH0) + ((q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanP6) / (13 : Rat))) = N3.frac (39754242888619495119297340761385291602746344492804997485278999552703861945991966718039971455502832028237977943514483904581267523630155395358750937552503) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18974134269 : Int) * 274877906944 - (4743533567 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G017082P03AtanUp - q11EdgeS000G017082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((39754242888619495119297340761385291602746344492804997485278999552703861945991966718039971455502832028237977943514483904581267523630155395358750937552503 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanH0) + ((q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P03AtanUp - q11EdgeS000G017082P03AtanDown)) = N3.frac (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082P03AtanSeries.lo = N3.frac (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7cadd3f98430e8e2
  have hBridge52 : q11EdgeS000G017082P03AtanSeries.hi = N3.frac (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5204cd4b7ba1cdcc
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanH0) - ((q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanP6) / (13 : Rat))) = q11EdgeS000G017082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanH0) + ((q11EdgeS000G017082P03AtanDown * q11EdgeS000G017082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P03AtanUp - q11EdgeS000G017082P03AtanDown)) = q11EdgeS000G017082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e9f1b088df3db411 : q11EdgeS000G017082P03AtanShifted.lo = N3.frac (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1cc05bb8239167c : q11EdgeS000G017082P03AtanShifted.hi = N3.frac (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanShifted_exact : atanS q11EdgeS000G017082P03AtanReduced = q11EdgeS000G017082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082P03AtanReduced q11EdgeS000G017082P03AtanRatio q11EdgeS000G017082P03AtanIndex q11EdgeS000G017082P03AtanSeries q11EdgeS000G017082P03AtanShifted
    q11EdgeS000G017082P03AtanIndex_exact q11EdgeS000G017082P03AtanRatio_exact q11EdgeS000G017082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P03AtanSeries.lo = N3.frac (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7cadd3f98430e8e2
  have hBridge5 : q11EdgeS000G017082P03AtanSeries.hi = N3.frac (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5204cd4b7ba1cdcc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082P03AtanSeries.lo) = N3.frac (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082P03AtanSeries.hi) = N3.frac (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082P03AtanShifted.lo = N3.frac (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9f1b088df3db411
  have hBridge17 : q11EdgeS000G017082P03AtanShifted.hi = N3.frac (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1cc05bb8239167c
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082P03AtanSeries.lo) = q11EdgeS000G017082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082P03AtanSeries.hi) = q11EdgeS000G017082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_69bae60ed0fde82f : q11EdgeS000G017082P03AtanPositive.lo = N3.frac (68268018436312442042684205782889487889732234233323308974815153760915150946234775259230391602848166598992797497001004238867354865129698873131906753818832436035528539813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40cb7c257ee7e24d : q11EdgeS000G017082P03AtanPositive.hi = N3.frac (68268018436352408412942939674121580227181810938999184651360202819411138776761154208480116938445124529591114627998329436274025368797539202550513243648541726793433760091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G017082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P03AtanPositive_exact : atanP q11EdgeS000G017082P03AtanMagnitude = q11EdgeS000G017082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082P03AtanMagnitude q11EdgeS000G017082P03AtanReduced q11EdgeS000G017082P03AtanShifted q11EdgeS000G017082P03AtanPositive
    q11EdgeS000G017082P03AtanReduced_exact q11EdgeS000G017082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P03AtanMagnitude = N3.frac (556643851241469933591) (9605933131250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9605933131250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9605933131249999999 rfl
  have hInt7 : (1 : Int) * 9605933131250000000 < (556643851241469933591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547037918110219933590 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082P03AtanShifted.lo = N3.frac (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9f1b088df3db411
  have hBridge24 : q11EdgeS000G017082P03AtanShifted.hi = N3.frac (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1cc05bb8239167c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (39754242890714883940794659954012126222030515004802423091177255042328164411405848108956324060701441684519672651398294962869540162671183627701851557041783 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68268018436312442042684205782889487889732234233323308974815153760915150946234775259230391602848166598992797497001004238867354865129698873131906753818832436035528539813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P03AtanShifted.hi) = N3.frac (68268018436312442042684205782889487889732234233323308974815153760915150946234775259230391602848166598992797497001004238867354865129698873131906753818832436035528539813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (39754242888619495119293074387123762115881032966200510218513330789566987442482154866711257734118822898760131368517321712360763244855555892696036820019593 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68268018436352408412942939674121580227181810938999184651360202819411138776761154208480116938445124529591114627998329436274025368797539202550513243648541726793433760091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P03AtanShifted.lo) = N3.frac (68268018436352408412942939674121580227181810938999184651360202819411138776761154208480116938445124529591114627998329436274025368797539202550513243648541726793433760091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082P03AtanPositive.lo = N3.frac (68268018436312442042684205782889487889732234233323308974815153760915150946234775259230391602848166598992797497001004238867354865129698873131906753818832436035528539813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69bae60ed0fde82f
  have hBridge46 : q11EdgeS000G017082P03AtanPositive.hi = N3.frac (68268018436352408412942939674121580227181810938999184651360202819411138776761154208480116938445124529591114627998329436274025368797539202550513243648541726793433760091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40cb7c257ee7e24d
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68268018436312442042684205782889487889732234233323308974815153760915150946234775259230391602848166598992797497001004238867354865129698873131906753818832436035528539813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68268018436312442042684205782889487889732234233323308974815153760915150946234775259230391602848166598992797497001004238867354865129698873131906753818832436035528539813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P03AtanShifted.hi) = q11EdgeS000G017082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68268018436352408412942939674121580227181810938999184651360202819411138776761154208480116938445124529591114627998329436274025368797539202550513243648541726793433760091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68268018436352408412942939674121580227181810938999184651360202819411138776761154208480116938445124529591114627998329436274025368797539202550513243648541726793433760091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P03AtanShifted.lo) = q11EdgeS000G017082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082P03AtanValue_exact : atanI q11EdgeS000G017082P03AtanArgument = q11EdgeS000G017082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082P03AtanArgument q11EdgeS000G017082P03AtanMagnitude q11EdgeS000G017082P03AtanPositive q11EdgeS000G017082P03AtanValue
    q11EdgeS000G017082P03AtanMagnitude_exact q11EdgeS000G017082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P03AtanArgument = N3.frac (556643851241469933591) (9605933131250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9605933131250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9605933131249999999 rfl
  have hInt7 : (0 : Int) * 9605933131250000000 ≤ (556643851241469933591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556643851241469933591 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P03AtanPositive.lo = N3.frac (68268018436312442042684205782889487889732234233323308974815153760915150946234775259230391602848166598992797497001004238867354865129698873131906753818832436035528539813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69bae60ed0fde82f
  have hBridge10 : q11EdgeS000G017082P03AtanPositive.hi = N3.frac (68268018436352408412942939674121580227181810938999184651360202819411138776761154208480116938445124529591114627998329436274025368797539202550513243648541726793433760091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40cb7c257ee7e24d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1708136575070 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68268018436312442042684205782889487889732234233323308974815153760915150946234775259230391602848166598992797497001004238867354865129698873131906753818832436035528539813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28172437155800520916173885150801544995571051142458621358375474348948187213219860013374190917285216145775549812235373058549097920600862293852464557211384978296052645888 rfl
  have hInt13 : (68268018436312442042684205782889487889732234233323308974815153760915150946234775259230391602848166598992797497001004238867354865129698873131906753818832436035528539813 : Int) * 1099511627776 < ((1708136575070 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15771051422006938478383629604208822580193199900148761607390377290528334654010246973600555461619470054503951472878302356552606474547119209779360748388615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G017082P03AtanPositive.lo) = N3.frac (1708136575070) 1099511627776 := root129_rdn_cert (1708136575070 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1708136575072 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68268018436352408412942939674121580227181810938999184651360202819411138776761154208480116938445124529591114627998329436274025368797539202550513243648541726793433760091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28172437397471876551032750555311945399660523472103392493309444616617406742575750689518535484328636254631302629750516971760292546964962124481890577706226466087675887615 rfl
  have hInt17 : (68268018436352408412942939674121580227181810938999184651360202819411138776761154208480116938445124529591114627998329436274025368797539202550513243648541726793433760091 : Int) * 1099511627776 ≤ (1708136575072 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15771051180335582843524764199698422176103727570503990472456407022859115124654356297456210894576049945648198655363158443341411848183019379149934727893773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G017082P03AtanPositive.hi) = N3.frac (1708136575072) 1099511627776 := root129_rup_cert (1708136575072 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082P03AtanValue.lo = N3.frac (854068287535) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G017082P03AtanValue.hi = N3.frac (53379267971) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708136575070 : Int) * 549755813888 = (854068287535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082P03AtanPositive.lo) = q11EdgeS000G017082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708136575072 : Int) * 34359738368 = (53379267971 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082P03AtanPositive.hi) = q11EdgeS000G017082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082P03 : EV := ⟨⟨((-775238660681 : Rat) / 1099511627776), ((-387619330337 : Rat) / 549755813888)⟩, ⟨((79342116163 : Rat) / 137438953472), ((634736929307 : Rat) / 1099511627776)⟩, ⟨((854068287535 : Rat) / 549755813888), ((53379267971 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS000G017082P03AtU_exact : edge q11EdgeS000G017082P03U q11EdgeS000G017082Y = q11EdgeS000G017082P03 := by
  refine q11Edge082_exact q11EdgeS000G017082P03U q11EdgeS000G017082Y q11EdgeS000G017082P03LogArgument q11EdgeS000G017082P03AtanArgument q11EdgeS000G017082P03LogValue q11EdgeS000G017082P03AtanValue q11EdgeS000G017082P03
    q11EdgeS000G017082P03LogArgument_exact q11EdgeS000G017082P03AtanArgument_exact q11EdgeS000G017082P03LogValue_exact q11EdgeS000G017082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P03U = N3.frac (556643851241469933591) (312556306448052201250) := rfl
  have hBridge5 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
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
  have hInt17 : 0 < (312556306448052201250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312556306448052201249 rfl
  have hInt18 : (0 : Int) * 312556306448052201250 ≤ (556643851241469933591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556643851241469933591 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082P03LogValue.lo = N3.frac (79342116163) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G017082P03LogValue.hi = N3.frac (634736929307) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79342116163 : Int) * (137438953472 : Int) = (79342116163 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.lo) = N3.frac (79342116163) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (634736929307 : Int) * (1099511627776 : Int) = (634736929307 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.hi) = N3.frac (634736929307) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082P03AtanValue.lo = N3.frac (854068287535) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G017082P03AtanValue.hi = N3.frac (53379267971) (34359738368) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79342116163 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-58096837309 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.lo) - (1 : Rat)) = N3.frac (-58096837309) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312556306448052201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (42957411659294020072625930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556643851241469933591 : Int) * (-58096837309 : Int) * (42957411659294020072625930240000 : Int) = (-32339247264630876405851361146619 : Int) * 312556306448052201250 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.lo) - (1 : Rat))) = N3.frac (-32339247264630876405851361146619) (42957411659294020072625930240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (854068287535 : Int) * (2147870582964701003631296512 : Int) = (102551535744780098674609375 : Int) * 250045045158441761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082P03AtanValue.lo) = N3.frac (102551535744780098674609375) (2147870582964701003631296512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42957411659294020072625930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42957411659294020072625930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32339247264630876405851361146619 : Int) * 2147870582964701003631296512 + (102551535744780098674609375 : Int) * 42957411659294020072625930240000) * (42957411659294020072625930240000 : Int) = (-30288216549735274432359173646619 : Int) * 42957411659294020072625930240000 * 2147870582964701003631296512 := rfl
  have hBridge57 : ((q11EdgeS000G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P03AtanValue.lo)) = N3.frac (-30288216549735274432359173646619) (42957411659294020072625930240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((634736929307 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464774698469 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.hi) - (1 : Rat)) = N3.frac (-464774698469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312556306448052201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343659293274352160581007441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556643851241469933591 : Int) * (-464774698469 : Int) * (343659293274352160581007441920000 : Int) = (-258713978115377079693086479372179 : Int) * 312556306448052201250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.hi) - (1 : Rat))) = N3.frac (-258713978115377079693086479372179) (343659293274352160581007441920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134241911435293812726956032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (53379267971 : Int) * (134241911435293812726956032 : Int) = (6409470984056260802421875 : Int) * 250045045158441761 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082P03AtanValue.hi) = N3.frac (6409470984056260802421875) (134241911435293812726956032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343659293274352160581007441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134241911435293812726956032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343659293274352160581007441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-258713978115377079693086479372179 : Int) * 134241911435293812726956032 + (6409470984056260802421875 : Int) * 343659293274352160581007441920000) * (343659293274352160581007441920000 : Int) = (-242305732396193052038886479372179 : Int) * 343659293274352160581007441920000 * 134241911435293812726956032 := rfl
  have hBridge77 : ((q11EdgeS000G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P03AtanValue.hi)) = N3.frac (-242305732396193052038886479372179) (343659293274352160581007441920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42957411659294020072625930240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-775238660681 : Int) * 42957411659294020072625930240000 ≤ (-30288216549735274432359173646619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42055954085547085889038404550656 rfl
  have hInt80 : (-30288216549735274432359173646619 : Int) * 1099511627776 < ((-775238660681 : Int)+1) * 42957411659294020072625930240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901457573746934183587525689343 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P03AtanValue.lo))) = N3.frac (-775238660681) 1099511627776 := root129_rdn_cert (-775238660681 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343659293274352160581007441920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-775238660674 : Int)-1) * 343659293274352160581007441920000 < (-242305732396193052038886479372179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131724704295190531286271677956095 rfl
  have hInt84 : (-242305732396193052038886479372179 : Int) * 1099511627776 ≤ (-775238660674 : Int) * 343659293274352160581007441920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211934588979161629294735763963904 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P03AtanValue.hi))) = N3.frac (-775238660674) 1099511627776 := root129_rup_cert (-775238660674 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082P03.g.lo = N3.frac (-775238660681) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-775238660681 : Int) * 1099511627776 = (-775238660681 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P03AtanValue.lo))) = q11EdgeS000G017082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082P03.g.hi = N3.frac (-387619330337) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-775238660674 : Int) * 549755813888 = (-387619330337 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P03AtanValue.hi))) = q11EdgeS000G017082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082P03.l.lo = N3.frac (79342116163) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79342116163 : Int) * 137438953472 = (79342116163 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.lo) = q11EdgeS000G017082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082P03.l.hi = N3.frac (634736929307) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (634736929307 : Int) * 1099511627776 = (634736929307 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P03LogValue.hi) = q11EdgeS000G017082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082P03.a.lo = N3.frac (854068287535) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854068287535 : Int) * 549755813888 = (854068287535 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G017082P03AtanValue.lo = q11EdgeS000G017082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082P03.a.hi = N3.frac (53379267971) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (53379267971 : Int) * 34359738368 = (53379267971 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS000G017082P03AtanValue.hi = q11EdgeS000G017082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082P03_exact : edge (q11EdgeS000G017082X - pinnedEdge 3) q11EdgeS000G017082Y = q11EdgeS000G017082P03 := by
  rw [q11EdgeS000G017082P03U_exact]
  exact q11EdgeS000G017082P03AtU_exact

end Li2Lean.P0.Q11Data
end
