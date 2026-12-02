/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G003.Coordinates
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
def q11EdgeS003G003082E0U : Rat := ((751576320960960644969 : Rat) / 315320765905721405000)
def q11EdgeS003G003082E0LogArgument : Rat := ((569489584506148437582356679339236465010961 : Rat) / 99427185411370758423280913475174025000000)
def q11EdgeS003G003082E0AtanArgument : Rat := ((751576320960960644969 : Rat) / 67989839512500000000)
theorem q11EdgeS003G003082E0U_exact : q11EdgeS003G003082X = q11EdgeS003G003082E0U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : q11EdgeS003G003082E0U = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751576320960960644969 : Int) * 315320765905721405000 = (751576320960960644969 : Int) * 315320765905721405000 := rfl
  have hBridge6 : q11EdgeS003G003082X = q11EdgeS003G003082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G003082E0LogArgument_exact : q11EdgeS003G003082E0U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082E0LogArgument := by
  have hBridge1 : q11EdgeS003G003082E0U = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hInt2 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751576320960960644969 : Int) * (751576320960960644969 : Int) * (99427185411370758423280913475174025000000 : Int) = (564866966229212931344700429339236465010961 : Int) * 315320765905721405000 * 315320765905721405000 := rfl
  have hBridge6 : (q11EdgeS003G003082E0U * q11EdgeS003G003082E0U) = N3.frac (564866966229212931344700429339236465010961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0U ^ 2) = (q11EdgeS003G003082E0U * q11EdgeS003G003082E0U) := pow_two q11EdgeS003G003082E0U
  have hBridge8 : (q11EdgeS003G003082E0U ^ 2) = N3.frac (564866966229212931344700429339236465010961) (99427185411370758423280913475174025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt10 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13597967902500000 : Int) * (13597967902500000 : Int) * (3977087416454830336931236539006961 : Int) = (184904731077420249506250000000000 : Int) * 63064153181144281 * 63064153181144281 := rfl
  have hBridge14 : (q11EdgeS003G003082Y * q11EdgeS003G003082Y) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G003082Y ^ 2) = (q11EdgeS003G003082Y * q11EdgeS003G003082Y) := pow_two q11EdgeS003G003082Y
  have hBridge16 : (q11EdgeS003G003082Y ^ 2) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := hBridge15.trans hBridge14
  have hInt17 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((564866966229212931344700429339236465010961 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 99427185411370758423280913475174025000000) * (99427185411370758423280913475174025000000 : Int) = (569489584506148437582356679339236465010961 : Int) * 99427185411370758423280913475174025000000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082E0U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (569489584506148437582356679339236465010961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082E0LogArgument = N3.frac (569489584506148437582356679339236465010961) (99427185411370758423280913475174025000000) := rfl
  have hInt23 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (569489584506148437582356679339236465010961 : Int) * 99427185411370758423280913475174025000000 = (569489584506148437582356679339236465010961 : Int) * 99427185411370758423280913475174025000000 := rfl
  have hBridge26 : ((q11EdgeS003G003082E0U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082E0AtanArgument_exact : q11EdgeS003G003082E0U / q11EdgeS003G003082Y = q11EdgeS003G003082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G003082E0U = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751576320960960644969 : Int) * 63064153181144281 * (67989839512500000000 : Int) = (751576320960960644969 : Int) * 315320765905721405000 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082E0U / q11EdgeS003G003082Y) = N3.frac (751576320960960644969) (67989839512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082E0AtanArgument = N3.frac (751576320960960644969) (67989839512500000000) := rfl
  have hInt10 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751576320960960644969 : Int) * 67989839512500000000 = (751576320960960644969 : Int) * 67989839512500000000 := rfl
  have hBridge13 : (q11EdgeS003G003082E0U / q11EdgeS003G003082Y) = q11EdgeS003G003082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082E0LogK : Int := 3
def q11EdgeS003G003082E0LogDown : Rat := ((393604888763 : Rat) / 549755813888)
def q11EdgeS003G003082E0LogUp : Rat := ((787209777527 : Rat) / 1099511627776)
def q11EdgeS003G003082E0LogY : Rat := ((-156150925125 : Rat) / 943360702651)
theorem q11EdgeS003G003082E0LogK_exact : logRed q11EdgeS003G003082E0LogArgument = q11EdgeS003G003082E0LogK := by
  have hBridge1 : q11EdgeS003G003082E0LogArgument = N3.frac (569489584506148437582356679339236465010961) (99427185411370758423280913475174025000000) := rfl
  have hInt2 : (99427185411370758423280913475174025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12908518913416513805450446540759422334641 : Int) * 569489584506148437582356679339236465010961 + (-73936187997036659682732153118913282388731 : Int) * 99427185411370758423280913475174025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082E0LogArgument.num = (569489584506148437582356679339236465010961 : Int) ∧ q11EdgeS003G003082E0LogArgument.den = (99427185411370758423280913475174025000000 : Nat) := N3.canonical hInt2 (12908518913416513805450446540759422334641) (-73936187997036659682732153118913282388731) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 569489584506148437582356679339236465010961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (569489584506148437582356679339236465010961 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 569489584506148437582356679339236465010961 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99427185411370758423280913475174025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99427185411370758423280913475174025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99427185411370758423280913475174025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397708741645483033693123653900696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (569489584506148437582356679339236465010961 : Int) * 1 * (397708741645483033693123653900696100000000 : Int) = (569489584506148437582356679339236465010961 : Int) * 99427185411370758423280913475174025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082E0LogArgument / pow2z (2 : Int)) = N3.frac (569489584506148437582356679339236465010961) (397708741645483033693123653900696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (397708741645483033693123653900696100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397708741645483033693123653900696099999999 rfl
  have hInt41 : (4 : Int) * 397708741645483033693123653900696100000000 < (569489584506148437582356679339236465010961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117633786936513177974575422414924995032882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G003082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G003082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 569489584506148437582356679339236465010961 : Int) - (Nat.log2 99427185411370758423280913475174025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G003082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G003082E0LogDown_exact : rdn (q11EdgeS003G003082E0LogArgument / pow2z q11EdgeS003G003082E0LogK) = q11EdgeS003G003082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G003082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G003082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E0LogArgument = N3.frac (569489584506148437582356679339236465010961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (795417483290966067386247307801392200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (569489584506148437582356679339236465010961 : Int) * 1 * (795417483290966067386247307801392200000000 : Int) = (569489584506148437582356679339236465010961 : Int) * 99427185411370758423280913475174025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E0LogArgument / pow2z q11EdgeS003G003082E0LogK) = N3.frac (569489584506148437582356679339236465010961) (795417483290966067386247307801392200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (795417483290966067386247307801392200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (787209777526 : Int) * 795417483290966067386247307801392200000000 ≤ (569489584506148437582356679339236465010961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60957453713259072159555794106101592052736 rfl
  have hInt18 : (569489584506148437582356679339236465010961 : Int) * 1099511627776 < ((787209777526 : Int)+1) * 795417483290966067386247307801392200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734460029577706995226691513695290607947263 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082E0LogArgument / pow2z q11EdgeS003G003082E0LogK)) = N3.frac (787209777526) 1099511627776 := root129_rdn_cert (787209777526 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082E0LogDown = N3.frac (393604888763) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787209777526 : Int) * 549755813888 = (393604888763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082E0LogArgument / pow2z q11EdgeS003G003082E0LogK)) = q11EdgeS003G003082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082E0LogUp_exact : rup (q11EdgeS003G003082E0LogArgument / pow2z q11EdgeS003G003082E0LogK) = q11EdgeS003G003082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G003082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G003082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E0LogArgument = N3.frac (569489584506148437582356679339236465010961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (795417483290966067386247307801392200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (569489584506148437582356679339236465010961 : Int) * 1 * (795417483290966067386247307801392200000000 : Int) = (569489584506148437582356679339236465010961 : Int) * 99427185411370758423280913475174025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E0LogArgument / pow2z q11EdgeS003G003082E0LogK) = N3.frac (569489584506148437582356679339236465010961) (795417483290966067386247307801392200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (795417483290966067386247307801392200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((787209777527 : Int)-1) * 795417483290966067386247307801392200000000 < (569489584506148437582356679339236465010961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60957453713259072159555794106101592052735 rfl
  have hInt18 : (569489584506148437582356679339236465010961 : Int) * 1099511627776 ≤ (787209777527 : Int) * 795417483290966067386247307801392200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 734460029577706995226691513695290607947264 rfl
  have hBridge19 : (rup (q11EdgeS003G003082E0LogArgument / pow2z q11EdgeS003G003082E0LogK)) = N3.frac (787209777527) 1099511627776 := root129_rup_cert (787209777527 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082E0LogUp = N3.frac (787209777527) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787209777527 : Int) * 1099511627776 = (787209777527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082E0LogArgument / pow2z q11EdgeS003G003082E0LogK)) = q11EdgeS003G003082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082E0LogY_exact : logCoordinate q11EdgeS003G003082E0LogDown = q11EdgeS003G003082E0LogY := by
  have hBridge1 : q11EdgeS003G003082E0LogDown = N3.frac (393604888763) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((393604888763 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-156150925125 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082E0LogDown - (1 : Rat)) = N3.frac (-156150925125) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((393604888763 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (943360702651 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082E0LogDown + (1 : Rat)) = N3.frac (943360702651) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-156150925125 : Int) * 549755813888 * (943360702651 : Int) = (-156150925125 : Int) * 549755813888 * (943360702651 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082E0LogDown - (1 : Rat)) / (q11EdgeS003G003082E0LogDown + (1 : Rat))) = N3.frac (-156150925125) (943360702651) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082E0LogDown = ((q11EdgeS003G003082E0LogDown - (1 : Rat)) / (q11EdgeS003G003082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082E0LogDown = N3.frac (-156150925125) (943360702651) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt23 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-156150925125 : Int) * 943360702651 = (-156150925125 : Int) * 943360702651 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082E0LogDown = q11EdgeS003G003082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082E0LogH0 : Rat := ((43379329511039255673764556676485768405445098087550638939232885717169256994395803465394648582471450305072239354727898987452 : Rat) / 42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077)
def q11EdgeS003G003082E0LogH1 : Rat := ((49106036615269573886412196080733830473433853219206252710500212786386692693171552525576998187142477 : Rat) / 144888603920006212953751699347312056665273352245668577149679957026760355619142148377271234951527431)
def q11EdgeS003G003082E0LogH2 : Rat := ((55354933635414509766867694738447803891547511679717983347173107407621158752 : Rat) / 271348493914272871444423442040240268085128706510771222584606493896734309385)
def q11EdgeS003G003082E0LogH3 : Rat := ((8901528881878447737614768335236294662876330839111 : Rat) / 60982026045495510407250590111295766876677106561277)
def q11EdgeS003G003082E0LogH4 : Rat := ((10008671571124613029096436 : Rat) / 88103012115312655404352299)
def q11EdgeS003G003082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082E0LogP1 : Rat := ((24383111417393356265625 : Rat) / 889929415306188438427801)
def q11EdgeS003G003082E0LogP2 : Rat := ((594536122393018247191773573432956445556640625 : Rat) / 791974364227214420873384287159685284112689695601)
def q11EdgeS003G003082E0LogP3 : Rat := ((14496640513973977093074748003139847387782012402330949405670166015625 : Rat) / 704801282894215250504995953351273423597736900027977201518458425705803401)
def q11EdgeS003G003082E0LogP4 : Rat := ((353473200830125973275732243927518340612168229057601713515973926815446567595005035400390625 : Rat) / 627223393593100488977280083754597647901616243487742758223722757691603271078537438862646038751201)
def q11EdgeS003G003082E0LogP5 : Rat := ((8618776438903619394804797768790161955366184112695978762486474889855282246916220621239649132825434207916259765625 : Rat) / 558184547926671217621422254526391676975760147361314956135422990741308414876520552773086379318467118512411542837840539001)
def q11EdgeS003G003082E0LogP6 : Rat := ((210152586191391694742351358657000262027332878535003124525549791551880138634784119093566645179479440244098787676193751394748687744140625 : Rat) / 496744848369331634679365504889292076173443556379622261729465657774424595539699009254249661412429797393962152287422596417861266782365290863166801)
theorem q11EdgeS003G003082E0LogH6_exact : hsum (q11EdgeS003G003082E0LogY ^ 2) 6 0 = q11EdgeS003G003082E0LogH6 := by
  have hBridge1 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt2 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge6 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge8 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082E0LogH5_exact : hsum (q11EdgeS003G003082E0LogY ^ 2) 5 1 = q11EdgeS003G003082E0LogH5 := by
  have hBridge1 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt2 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge6 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge8 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24383111417393356265625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 889929415306188438427801 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH6)) = q11EdgeS003G003082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082E0LogY ^ 2) 5 0 q11EdgeS003G003082E0LogH6 q11EdgeS003G003082E0LogH5 q11EdgeS003G003082E0LogH6_exact hBridge32
theorem q11EdgeS003G003082E0LogH4_exact : hsum (q11EdgeS003G003082E0LogY ^ 2) 4 2 = q11EdgeS003G003082E0LogH4 := by
  have hBridge1 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt2 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge6 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge8 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E0LogH4 = N3.frac (10008671571124613029096436) (88103012115312655404352299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9789223568368072822705811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24383111417393356265625 : Int) * (1 : Int) * (9789223568368072822705811 : Int) = (24383111417393356265625 : Int) * 889929415306188438427801 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH5) = N3.frac (24383111417393356265625) (9789223568368072822705811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9789223568368072822705811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88103012115312655404352299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9789223568368072822705811 + (24383111417393356265625 : Int) * 9) * (88103012115312655404352299 : Int) = (10008671571124613029096436 : Int) * 9 * 9789223568368072822705811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH5)) = N3.frac (10008671571124613029096436) (88103012115312655404352299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88103012115312655404352299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88103012115312655404352299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10008671571124613029096436 : Int) * 88103012115312655404352299 = (10008671571124613029096436 : Int) * 88103012115312655404352299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH5)) = q11EdgeS003G003082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082E0LogY ^ 2) 4 1 q11EdgeS003G003082E0LogH5 q11EdgeS003G003082E0LogH4 q11EdgeS003G003082E0LogH5_exact hBridge32
theorem q11EdgeS003G003082E0LogH3_exact : hsum (q11EdgeS003G003082E0LogY ^ 2) 3 3 = q11EdgeS003G003082E0LogH3 := by
  have hBridge1 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt2 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge6 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge8 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E0LogH3 = N3.frac (8901528881878447737614768335236294662876330839111) (60982026045495510407250590111295766876677106561277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082E0LogH4 = N3.frac (10008671571124613029096436) (88103012115312655404352299) := rfl
  have hInt19 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88103012115312655404352299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8711718006499358629607227158756538125239586651611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24383111417393356265625 : Int) * (10008671571124613029096436 : Int) * (8711718006499358629607227158756538125239586651611 : Int) = (27115839339869872572505882354250933948106312500 : Int) * 889929415306188438427801 * 88103012115312655404352299 := rfl
  have hBridge23 : ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH4) = N3.frac (27115839339869872572505882354250933948106312500) (8711718006499358629607227158756538125239586651611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8711718006499358629607227158756538125239586651611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60982026045495510407250590111295766876677106561277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8711718006499358629607227158756538125239586651611 + (27115839339869872572505882354250933948106312500 : Int) * 7) * (60982026045495510407250590111295766876677106561277 : Int) = (8901528881878447737614768335236294662876330839111 : Int) * 7 * 8711718006499358629607227158756538125239586651611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH4)) = N3.frac (8901528881878447737614768335236294662876330839111) (60982026045495510407250590111295766876677106561277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60982026045495510407250590111295766876677106561277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60982026045495510407250590111295766876677106561277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8901528881878447737614768335236294662876330839111 : Int) * 60982026045495510407250590111295766876677106561277 = (8901528881878447737614768335236294662876330839111 : Int) * 60982026045495510407250590111295766876677106561277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH4)) = q11EdgeS003G003082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082E0LogY ^ 2) 3 2 q11EdgeS003G003082E0LogH4 q11EdgeS003G003082E0LogH3 q11EdgeS003G003082E0LogH4_exact hBridge32
theorem q11EdgeS003G003082E0LogH2_exact : hsum (q11EdgeS003G003082E0LogY ^ 2) 2 4 = q11EdgeS003G003082E0LogH2 := by
  have hBridge1 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt2 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge6 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge8 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E0LogH2 = N3.frac (55354933635414509766867694738447803891547511679717983347173107407621158752) (271348493914272871444423442040240268085128706510771222584606493896734309385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082E0LogH3 = N3.frac (8901528881878447737614768335236294662876330839111) (60982026045495510407250590111295766876677106561277) := rfl
  have hInt19 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60982026045495510407250590111295766876677106561277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54269698782854574288884688408048053617025741302154244516921298779346861877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24383111417393356265625 : Int) * (8901528881878447737614768335236294662876330839111 : Int) * (54269698782854574288884688408048053617025741302154244516921298779346861877 : Int) = (217046970511987095596601266079950054904354075512747766050361725654859375 : Int) * 889929415306188438427801 * 60982026045495510407250590111295766876677106561277 := rfl
  have hBridge23 : ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH3) = N3.frac (217046970511987095596601266079950054904354075512747766050361725654859375) (54269698782854574288884688408048053617025741302154244516921298779346861877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54269698782854574288884688408048053617025741302154244516921298779346861877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (271348493914272871444423442040240268085128706510771222584606493896734309385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54269698782854574288884688408048053617025741302154244516921298779346861877 + (217046970511987095596601266079950054904354075512747766050361725654859375 : Int) * 5) * (271348493914272871444423442040240268085128706510771222584606493896734309385 : Int) = (55354933635414509766867694738447803891547511679717983347173107407621158752 : Int) * 5 * 54269698782854574288884688408048053617025741302154244516921298779346861877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH3)) = N3.frac (55354933635414509766867694738447803891547511679717983347173107407621158752) (271348493914272871444423442040240268085128706510771222584606493896734309385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (271348493914272871444423442040240268085128706510771222584606493896734309385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (271348493914272871444423442040240268085128706510771222584606493896734309385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55354933635414509766867694738447803891547511679717983347173107407621158752 : Int) * 271348493914272871444423442040240268085128706510771222584606493896734309385 = (55354933635414509766867694738447803891547511679717983347173107407621158752 : Int) * 271348493914272871444423442040240268085128706510771222584606493896734309385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH3)) = q11EdgeS003G003082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082E0LogY ^ 2) 2 3 q11EdgeS003G003082E0LogH3 q11EdgeS003G003082E0LogH2 q11EdgeS003G003082E0LogH3_exact hBridge32
theorem q11EdgeS003G003082E0LogH1_exact : hsum (q11EdgeS003G003082E0LogY ^ 2) 1 5 = q11EdgeS003G003082E0LogH1 := by
  have hBridge1 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt2 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge6 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge8 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E0LogH1 = N3.frac (49106036615269573886412196080733830473433853219206252710500212786386692693171552525576998187142477) (144888603920006212953751699347312056665273352245668577149679957026760355619142148377271234951527431) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082E0LogH2 = N3.frac (55354933635414509766867694738447803891547511679717983347173107407621158752) (271348493914272871444423442040240268085128706510771222584606493896734309385) := rfl
  have hInt19 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (271348493914272871444423442040240268085128706510771222584606493896734309385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48296201306668737651250566449104018888424450748556192383226652342253451873047382792423744983842477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24383111417393356265625 : Int) * (55354933635414509766867694738447803891547511679717983347173107407621158752 : Int) * (48296201306668737651250566449104018888424450748556192383226652342253451873047382792423744983842477 : Int) = (269945102866945411720543210543270528336467490216686775757853481377746940041389911051084401100000 : Int) * 889929415306188438427801 * 271348493914272871444423442040240268085128706510771222584606493896734309385 := rfl
  have hBridge23 : ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH2) = N3.frac (269945102866945411720543210543270528336467490216686775757853481377746940041389911051084401100000) (48296201306668737651250566449104018888424450748556192383226652342253451873047382792423744983842477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48296201306668737651250566449104018888424450748556192383226652342253451873047382792423744983842477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (144888603920006212953751699347312056665273352245668577149679957026760355619142148377271234951527431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48296201306668737651250566449104018888424450748556192383226652342253451873047382792423744983842477 + (269945102866945411720543210543270528336467490216686775757853481377746940041389911051084401100000 : Int) * 3) * (144888603920006212953751699347312056665273352245668577149679957026760355619142148377271234951527431 : Int) = (49106036615269573886412196080733830473433853219206252710500212786386692693171552525576998187142477 : Int) * 3 * 48296201306668737651250566449104018888424450748556192383226652342253451873047382792423744983842477 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH2)) = N3.frac (49106036615269573886412196080733830473433853219206252710500212786386692693171552525576998187142477) (144888603920006212953751699347312056665273352245668577149679957026760355619142148377271234951527431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144888603920006212953751699347312056665273352245668577149679957026760355619142148377271234951527431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144888603920006212953751699347312056665273352245668577149679957026760355619142148377271234951527431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49106036615269573886412196080733830473433853219206252710500212786386692693171552525576998187142477 : Int) * 144888603920006212953751699347312056665273352245668577149679957026760355619142148377271234951527431 = (49106036615269573886412196080733830473433853219206252710500212786386692693171552525576998187142477 : Int) * 144888603920006212953751699347312056665273352245668577149679957026760355619142148377271234951527431 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH2)) = q11EdgeS003G003082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082E0LogY ^ 2) 1 4 q11EdgeS003G003082E0LogH2 q11EdgeS003G003082E0LogH1 q11EdgeS003G003082E0LogH2_exact hBridge32
theorem q11EdgeS003G003082E0LogH0_exact : hsum (q11EdgeS003G003082E0LogY ^ 2) 0 6 = q11EdgeS003G003082E0LogH0 := by
  have hBridge1 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt2 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge6 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge8 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E0LogH0 = N3.frac (43379329511039255673764556676485768405445098087550638939232885717169256994395803465394648582471450305072239354727898987452) (42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082E0LogH1 = N3.frac (49106036615269573886412196080733830473433853219206252710500212786386692693171552525576998187142477) (144888603920006212953751699347312056665273352245668577149679957026760355619142148377271234951527431) := rfl
  have hInt19 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144888603920006212953751699347312056665273352245668577149679957026760355619142148377271234951527431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24383111417393356265625 : Int) * (49106036615269573886412196080733830473433853219206252710500212786386692693171552525576998187142477 : Int) * (42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077 : Int) = (399119320685571916915043077953609278311566740729387316805315430088509048903720901866997374949482179616550556214177484375 : Int) * 889929415306188438427801 * 144888603920006212953751699347312056665273352245668577149679957026760355619142148377271234951527431 := rfl
  have hBridge23 : ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH1) = N3.frac (399119320685571916915043077953609278311566740729387316805315430088509048903720901866997374949482179616550556214177484375) (42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077 + (399119320685571916915043077953609278311566740729387316805315430088509048903720901866997374949482179616550556214177484375 : Int) * 1) * (42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077 : Int) = (43379329511039255673764556676485768405445098087550638939232885717169256994395803465394648582471450305072239354727898987452 : Int) * 1 * 42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH1)) = N3.frac (43379329511039255673764556676485768405445098087550638939232885717169256994395803465394648582471450305072239354727898987452) (42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43379329511039255673764556676485768405445098087550638939232885717169256994395803465394648582471450305072239354727898987452 : Int) * 42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077 = (43379329511039255673764556676485768405445098087550638939232885717169256994395803465394648582471450305072239354727898987452 : Int) * 42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082E0LogY ^ 2) * q11EdgeS003G003082E0LogH1)) = q11EdgeS003G003082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082E0LogY ^ 2) 0 5 q11EdgeS003G003082E0LogH1 q11EdgeS003G003082E0LogH0 q11EdgeS003G003082E0LogH1_exact hBridge32
theorem q11EdgeS003G003082E0LogP0_exact : (q11EdgeS003G003082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082E0LogP0 := by
  have hBridge1 : q11EdgeS003G003082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082E0LogP1_exact : (q11EdgeS003G003082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082E0LogP1 := by
  have hBridge1 : q11EdgeS003G003082E0LogP1 = N3.frac (24383111417393356265625) (889929415306188438427801) := rfl
  have hBridge2 : q11EdgeS003G003082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt4 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge8 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge10 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24383111417393356265625 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 1 * 889929415306188438427801 := rfl
  have hBridge15 : (q11EdgeS003G003082E0LogP0 * (q11EdgeS003G003082E0LogY ^ 2)) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24383111417393356265625 : Int) * 889929415306188438427801 = (24383111417393356265625 : Int) * 889929415306188438427801 := rfl
  have hBridge19 : (q11EdgeS003G003082E0LogP0 * (q11EdgeS003G003082E0LogY ^ 2)) = q11EdgeS003G003082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E0LogY ^ 2) 0 q11EdgeS003G003082E0LogP0 q11EdgeS003G003082E0LogP1 q11EdgeS003G003082E0LogP0_exact hBridge19
theorem q11EdgeS003G003082E0LogP2_exact : (q11EdgeS003G003082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082E0LogP2 := by
  have hBridge1 : q11EdgeS003G003082E0LogP2 = N3.frac (594536122393018247191773573432956445556640625) (791974364227214420873384287159685284112689695601) := rfl
  have hBridge2 : q11EdgeS003G003082E0LogP1 = N3.frac (24383111417393356265625) (889929415306188438427801) := rfl
  have hBridge3 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt4 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge8 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge10 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge9.trans hBridge8
  have hInt11 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (791974364227214420873384287159685284112689695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24383111417393356265625 : Int) * (24383111417393356265625 : Int) * (791974364227214420873384287159685284112689695601 : Int) = (594536122393018247191773573432956445556640625 : Int) * 889929415306188438427801 * 889929415306188438427801 := rfl
  have hBridge15 : (q11EdgeS003G003082E0LogP1 * (q11EdgeS003G003082E0LogY ^ 2)) = N3.frac (594536122393018247191773573432956445556640625) (791974364227214420873384287159685284112689695601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (791974364227214420873384287159685284112689695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (791974364227214420873384287159685284112689695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (594536122393018247191773573432956445556640625 : Int) * 791974364227214420873384287159685284112689695601 = (594536122393018247191773573432956445556640625 : Int) * 791974364227214420873384287159685284112689695601 := rfl
  have hBridge19 : (q11EdgeS003G003082E0LogP1 * (q11EdgeS003G003082E0LogY ^ 2)) = q11EdgeS003G003082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E0LogY ^ 2) 1 q11EdgeS003G003082E0LogP1 q11EdgeS003G003082E0LogP2 q11EdgeS003G003082E0LogP1_exact hBridge19
theorem q11EdgeS003G003082E0LogP3_exact : (q11EdgeS003G003082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082E0LogP3 := by
  have hBridge1 : q11EdgeS003G003082E0LogP3 = N3.frac (14496640513973977093074748003139847387782012402330949405670166015625) (704801282894215250504995953351273423597736900027977201518458425705803401) := rfl
  have hBridge2 : q11EdgeS003G003082E0LogP2 = N3.frac (594536122393018247191773573432956445556640625) (791974364227214420873384287159685284112689695601) := rfl
  have hBridge3 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt4 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge8 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge10 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge9.trans hBridge8
  have hInt11 : (791974364227214420873384287159685284112689695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (704801282894215250504995953351273423597736900027977201518458425705803401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (594536122393018247191773573432956445556640625 : Int) * (24383111417393356265625 : Int) * (704801282894215250504995953351273423597736900027977201518458425705803401 : Int) = (14496640513973977093074748003139847387782012402330949405670166015625 : Int) * 791974364227214420873384287159685284112689695601 * 889929415306188438427801 := rfl
  have hBridge15 : (q11EdgeS003G003082E0LogP2 * (q11EdgeS003G003082E0LogY ^ 2)) = N3.frac (14496640513973977093074748003139847387782012402330949405670166015625) (704801282894215250504995953351273423597736900027977201518458425705803401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704801282894215250504995953351273423597736900027977201518458425705803401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (704801282894215250504995953351273423597736900027977201518458425705803401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14496640513973977093074748003139847387782012402330949405670166015625 : Int) * 704801282894215250504995953351273423597736900027977201518458425705803401 = (14496640513973977093074748003139847387782012402330949405670166015625 : Int) * 704801282894215250504995953351273423597736900027977201518458425705803401 := rfl
  have hBridge19 : (q11EdgeS003G003082E0LogP2 * (q11EdgeS003G003082E0LogY ^ 2)) = q11EdgeS003G003082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E0LogY ^ 2) 2 q11EdgeS003G003082E0LogP2 q11EdgeS003G003082E0LogP3 q11EdgeS003G003082E0LogP2_exact hBridge19
theorem q11EdgeS003G003082E0LogP4_exact : (q11EdgeS003G003082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082E0LogP4 := by
  have hBridge1 : q11EdgeS003G003082E0LogP4 = N3.frac (353473200830125973275732243927518340612168229057601713515973926815446567595005035400390625) (627223393593100488977280083754597647901616243487742758223722757691603271078537438862646038751201) := rfl
  have hBridge2 : q11EdgeS003G003082E0LogP3 = N3.frac (14496640513973977093074748003139847387782012402330949405670166015625) (704801282894215250504995953351273423597736900027977201518458425705803401) := rfl
  have hBridge3 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt4 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge8 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge10 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge9.trans hBridge8
  have hInt11 : (704801282894215250504995953351273423597736900027977201518458425705803401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (627223393593100488977280083754597647901616243487742758223722757691603271078537438862646038751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14496640513973977093074748003139847387782012402330949405670166015625 : Int) * (24383111417393356265625 : Int) * (627223393593100488977280083754597647901616243487742758223722757691603271078537438862646038751201 : Int) = (353473200830125973275732243927518340612168229057601713515973926815446567595005035400390625 : Int) * 704801282894215250504995953351273423597736900027977201518458425705803401 * 889929415306188438427801 := rfl
  have hBridge15 : (q11EdgeS003G003082E0LogP3 * (q11EdgeS003G003082E0LogY ^ 2)) = N3.frac (353473200830125973275732243927518340612168229057601713515973926815446567595005035400390625) (627223393593100488977280083754597647901616243487742758223722757691603271078537438862646038751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (627223393593100488977280083754597647901616243487742758223722757691603271078537438862646038751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (627223393593100488977280083754597647901616243487742758223722757691603271078537438862646038751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (353473200830125973275732243927518340612168229057601713515973926815446567595005035400390625 : Int) * 627223393593100488977280083754597647901616243487742758223722757691603271078537438862646038751201 = (353473200830125973275732243927518340612168229057601713515973926815446567595005035400390625 : Int) * 627223393593100488977280083754597647901616243487742758223722757691603271078537438862646038751201 := rfl
  have hBridge19 : (q11EdgeS003G003082E0LogP3 * (q11EdgeS003G003082E0LogY ^ 2)) = q11EdgeS003G003082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E0LogY ^ 2) 3 q11EdgeS003G003082E0LogP3 q11EdgeS003G003082E0LogP4 q11EdgeS003G003082E0LogP3_exact hBridge19
theorem q11EdgeS003G003082E0LogP5_exact : (q11EdgeS003G003082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082E0LogP5 := by
  have hBridge1 : q11EdgeS003G003082E0LogP5 = N3.frac (8618776438903619394804797768790161955366184112695978762486474889855282246916220621239649132825434207916259765625) (558184547926671217621422254526391676975760147361314956135422990741308414876520552773086379318467118512411542837840539001) := rfl
  have hBridge2 : q11EdgeS003G003082E0LogP4 = N3.frac (353473200830125973275732243927518340612168229057601713515973926815446567595005035400390625) (627223393593100488977280083754597647901616243487742758223722757691603271078537438862646038751201) := rfl
  have hBridge3 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt4 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge8 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge10 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge9.trans hBridge8
  have hInt11 : (627223393593100488977280083754597647901616243487742758223722757691603271078537438862646038751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (558184547926671217621422254526391676975760147361314956135422990741308414876520552773086379318467118512411542837840539001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (353473200830125973275732243927518340612168229057601713515973926815446567595005035400390625 : Int) * (24383111417393356265625 : Int) * (558184547926671217621422254526391676975760147361314956135422990741308414876520552773086379318467118512411542837840539001 : Int) = (8618776438903619394804797768790161955366184112695978762486474889855282246916220621239649132825434207916259765625 : Int) * 627223393593100488977280083754597647901616243487742758223722757691603271078537438862646038751201 * 889929415306188438427801 := rfl
  have hBridge15 : (q11EdgeS003G003082E0LogP4 * (q11EdgeS003G003082E0LogY ^ 2)) = N3.frac (8618776438903619394804797768790161955366184112695978762486474889855282246916220621239649132825434207916259765625) (558184547926671217621422254526391676975760147361314956135422990741308414876520552773086379318467118512411542837840539001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (558184547926671217621422254526391676975760147361314956135422990741308414876520552773086379318467118512411542837840539001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (558184547926671217621422254526391676975760147361314956135422990741308414876520552773086379318467118512411542837840539001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8618776438903619394804797768790161955366184112695978762486474889855282246916220621239649132825434207916259765625 : Int) * 558184547926671217621422254526391676975760147361314956135422990741308414876520552773086379318467118512411542837840539001 = (8618776438903619394804797768790161955366184112695978762486474889855282246916220621239649132825434207916259765625 : Int) * 558184547926671217621422254526391676975760147361314956135422990741308414876520552773086379318467118512411542837840539001 := rfl
  have hBridge19 : (q11EdgeS003G003082E0LogP4 * (q11EdgeS003G003082E0LogY ^ 2)) = q11EdgeS003G003082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E0LogY ^ 2) 4 q11EdgeS003G003082E0LogP4 q11EdgeS003G003082E0LogP5 q11EdgeS003G003082E0LogP4_exact hBridge19
theorem q11EdgeS003G003082E0LogP6_exact : (q11EdgeS003G003082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082E0LogP6 := by
  have hBridge1 : q11EdgeS003G003082E0LogP6 = N3.frac (210152586191391694742351358657000262027332878535003124525549791551880138634784119093566645179479440244098787676193751394748687744140625) (496744848369331634679365504889292076173443556379622261729465657774424595539699009254249661412429797393962152287422596417861266782365290863166801) := rfl
  have hBridge2 : q11EdgeS003G003082E0LogP5 = N3.frac (8618776438903619394804797768790161955366184112695978762486474889855282246916220621239649132825434207916259765625) (558184547926671217621422254526391676975760147361314956135422990741308414876520552773086379318467118512411542837840539001) := rfl
  have hBridge3 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hInt4 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge8 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge10 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge9.trans hBridge8
  have hInt11 : (558184547926671217621422254526391676975760147361314956135422990741308414876520552773086379318467118512411542837840539001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (496744848369331634679365504889292076173443556379622261729465657774424595539699009254249661412429797393962152287422596417861266782365290863166801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8618776438903619394804797768790161955366184112695978762486474889855282246916220621239649132825434207916259765625 : Int) * (24383111417393356265625 : Int) * (496744848369331634679365504889292076173443556379622261729465657774424595539699009254249661412429797393962152287422596417861266782365290863166801 : Int) = (210152586191391694742351358657000262027332878535003124525549791551880138634784119093566645179479440244098787676193751394748687744140625 : Int) * 558184547926671217621422254526391676975760147361314956135422990741308414876520552773086379318467118512411542837840539001 * 889929415306188438427801 := rfl
  have hBridge15 : (q11EdgeS003G003082E0LogP5 * (q11EdgeS003G003082E0LogY ^ 2)) = N3.frac (210152586191391694742351358657000262027332878535003124525549791551880138634784119093566645179479440244098787676193751394748687744140625) (496744848369331634679365504889292076173443556379622261729465657774424595539699009254249661412429797393962152287422596417861266782365290863166801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (496744848369331634679365504889292076173443556379622261729465657774424595539699009254249661412429797393962152287422596417861266782365290863166801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (496744848369331634679365504889292076173443556379622261729465657774424595539699009254249661412429797393962152287422596417861266782365290863166801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (210152586191391694742351358657000262027332878535003124525549791551880138634784119093566645179479440244098787676193751394748687744140625 : Int) * 496744848369331634679365504889292076173443556379622261729465657774424595539699009254249661412429797393962152287422596417861266782365290863166801 = (210152586191391694742351358657000262027332878535003124525549791551880138634784119093566645179479440244098787676193751394748687744140625 : Int) * 496744848369331634679365504889292076173443556379622261729465657774424595539699009254249661412429797393962152287422596417861266782365290863166801 := rfl
  have hBridge19 : (q11EdgeS003G003082E0LogP5 * (q11EdgeS003G003082E0LogY ^ 2)) = q11EdgeS003G003082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E0LogY ^ 2) 5 q11EdgeS003G003082E0LogP5 q11EdgeS003G003082E0LogP6 q11EdgeS003G003082E0LogP5_exact hBridge19
def q11EdgeS003G003082E0LogPositive : QI := ⟨((1918994051303 : Rat) / 1099511627776), ((959497025811 : Rat) / 549755813888)⟩
theorem q11EdgeS003G003082E0LogPositive_exact : logPos q11EdgeS003G003082E0LogArgument q11EdgeS003G003082E0LogK = q11EdgeS003G003082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082E0LogArgument q11EdgeS003G003082E0LogK q11EdgeS003G003082E0LogDown q11EdgeS003G003082E0LogUp q11EdgeS003G003082E0LogY q11EdgeS003G003082E0LogH0 q11EdgeS003G003082E0LogP6 q11EdgeS003G003082E0LogPositive
    q11EdgeS003G003082E0LogDown_exact q11EdgeS003G003082E0LogUp_exact q11EdgeS003G003082E0LogY_exact q11EdgeS003G003082E0LogH0_exact q11EdgeS003G003082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082E0LogDown = N3.frac (393604888763) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G003082E0LogUp = N3.frac (787209777527) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082E0LogY = N3.frac (-156150925125) (943360702651) := rfl
  have hBridge7 : q11EdgeS003G003082E0LogH0 = N3.frac (43379329511039255673764556676485768405445098087550638939232885717169256994395803465394648582471450305072239354727898987452) (42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077) := rfl
  have hBridge8 : q11EdgeS003G003082E0LogP6 = N3.frac (210152586191391694742351358657000262027332878535003124525549791551880138634784119093566645179479440244098787676193751394748687744140625) (496744848369331634679365504889292076173443556379622261729465657774424595539699009254249661412429797393962152287422596417861266782365290863166801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (393604888763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393604888762 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (943360702651 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943360702650 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-156150925125 : Int) * 1 < (0 : Int) * 943360702651 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156150925124 rfl
  have hBridge16 : q11EdgeS003G003082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G003082E0LogY) = N3.frac (156150925125) (943360702651) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-156150925125) (943360702651))
  have hInt18 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-156150925125 : Int) * (43379329511039255673764556676485768405445098087550638939232885717169256994395803465394648582471450305072239354727898987452 : Int) * (40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127 : Int) = (-6773722434450993673649740716468748070406748153767400515646063762559378575883781651539055299377186824037493655196194469538180566531500 : Int) * 943360702651 * 42980210190353683756849513598532159127133531346821251622427570287080747945492082563527651207521968125455688798513721503077 := rfl
  have hBridge22 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogH0) = N3.frac (-6773722434450993673649740716468748070406748153767400515646063762559378575883781651539055299377186824037493655196194469538180566531500) (40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6773722434450993673649740716468748070406748153767400515646063762559378575883781651539055299377186824037493655196194469538180566531500 : Int) * (40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127 : Int) = (-13547444868901987347299481432937496140813496307534801031292127525118757151767563303078110598754373648074987310392388939076361133063000 : Int) * 1 * 40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogH0)) = N3.frac (-13547444868901987347299481432937496140813496307534801031292127525118757151767563303078110598754373648074987310392388939076361133063000) (40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (496744848369331634679365504889292076173443556379622261729465657774424595539699009254249661412429797393962152287422596417861266782365290863166801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (468609569195957142450368681783213948944946328692568790523070549388855087305546937935137512097808614774777704646763247466528400238449086684431023686375889451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156150925125 : Int) * (210152586191391694742351358657000262027332878535003124525549791551880138634784119093566645179479440244098787676193751394748687744140625 : Int) * (468609569195957142450368681783213948944946328692568790523070549388855087305546937935137512097808614774777704646763247466528400238449086684431023686375889451 : Int) = (32815520751197113445259763172091268472935437019569992589430176650076993080934794701118608080618336260033181517528603219034266658127307891845703125 : Int) * 943360702651 * 496744848369331634679365504889292076173443556379622261729465657774424595539699009254249661412429797393962152287422596417861266782365290863166801 := rfl
  have hBridge32 : ((-q11EdgeS003G003082E0LogY) * q11EdgeS003G003082E0LogP6) = N3.frac (32815520751197113445259763172091268472935437019569992589430176650076993080934794701118608080618336260033181517528603219034266658127307891845703125) (468609569195957142450368681783213948944946328692568790523070549388855087305546937935137512097808614774777704646763247466528400238449086684431023686375889451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (943360702651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-156150925125 : Int) * (-156150925125 : Int) * (889929415306188438427801 : Int) = (24383111417393356265625 : Int) * 943360702651 * 943360702651 := rfl
  have hBridge37 : (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) = N3.frac (24383111417393356265625) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G003082E0LogY ^ 2) = (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogY) := pow_two q11EdgeS003G003082E0LogY
  have hBridge39 : (q11EdgeS003G003082E0LogY ^ 2) = N3.frac (24383111417393356265625) (889929415306188438427801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 889929415306188438427801 - (24383111417393356265625 : Int) * 1) * (889929415306188438427801 : Int) = (865546303888795082162176 : Int) * 1 * 889929415306188438427801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G003082E0LogY ^ 2)) = N3.frac (865546303888795082162176) (889929415306188438427801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (468609569195957142450368681783213948944946328692568790523070549388855087305546937935137512097808614774777704646763247466528400238449086684431023686375889451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (889929415306188438427801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (455770169643094347235247406088890222042619551836345869526456698460903893958951239667231784733447896696738132057526909816146130392118888675080309417837592576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (865546303888795082162176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (32815520751197113445259763172091268472935437019569992589430176650076993080934794701118608080618336260033181517528603219034266658127307891845703125 : Int) * 889929415306188438427801 * (455770169643094347235247406088890222042619551836345869526456698460903893958951239667231784733447896696738132057526909816146130392118888675080309417837592576 : Int) = (32815520751197113445259763172091268472935437019569992589430176650076993080934794701118608080618336260033181517528603219034266658127307891845703125 : Int) * 468609569195957142450368681783213948944946328692568790523070549388855087305546937935137512097808614774777704646763247466528400238449086684431023686375889451 * (865546303888795082162176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G003082E0LogY) * q11EdgeS003G003082E0LogP6) / ((1 : Rat) - (q11EdgeS003G003082E0LogY ^ 2))) = N3.frac (32815520751197113445259763172091268472935437019569992589430176650076993080934794701118608080618336260033181517528603219034266658127307891845703125) (455770169643094347235247406088890222042619551836345869526456698460903893958951239667231784733447896696738132057526909816146130392118888675080309417837592576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (455770169643094347235247406088890222042619551836345869526456698460903893958951239667231784733447896696738132057526909816146130392118888675080309417837592576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (227885084821547173617623703044445111021309775918172934763228349230451946979475619833615892366723948348369066028763454908073065196059444337540154708918796288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (32815520751197113445259763172091268472935437019569992589430176650076993080934794701118608080618336260033181517528603219034266658127307891845703125 : Int) * (227885084821547173617623703044445111021309775918172934763228349230451946979475619833615892366723948348369066028763454908073065196059444337540154708918796288 : Int) = (32815520751197113445259763172091268472935437019569992589430176650076993080934794701118608080618336260033181517528603219034266658127307891845703125 : Int) * 1 * 455770169643094347235247406088890222042619551836345869526456698460903893958951239667231784733447896696738132057526909816146130392118888675080309417837592576 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G003082E0LogY) * q11EdgeS003G003082E0LogP6) / ((1 : Rat) - (q11EdgeS003G003082E0LogY ^ 2)))) = N3.frac (32815520751197113445259763172091268472935437019569992589430176650076993080934794701118608080618336260033181517528603219034266658127307891845703125) (227885084821547173617623703044445111021309775918172934763228349230451946979475619833615892366723948348369066028763454908073065196059444337540154708918796288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G003082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G003082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G003082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G003082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((787209777527 : Int) * 549755813888 - (393604888763 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G003082E0LogUp - q11EdgeS003G003082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (787209777526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (393604888763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (787209777526 : Int) = (1 : Int) * 1099511627776 * (393604888763 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G003082E0LogUp - q11EdgeS003G003082E0LogDown) / q11EdgeS003G003082E0LogDown) = N3.frac (1) (787209777526) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (227885084821547173617623703044445111021309775918172934763228349230451946979475619833615892366723948348369066028763454908073065196059444337540154708918796288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13547444868901987347299481432937496140813496307534801031292127525118757151767563303078110598754373648074987310392388939076361133063000 : Int) * 227885084821547173617623703044445111021309775918172934763228349230451946979475619833615892366723948348369066028763454908073065196059444337540154708918796288 - (32815520751197113445259763172091268472935437019569992589430176650076993080934794701118608080618336260033181517528603219034266658127307891845703125 : Int) * 40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127) * (17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176 : Int) = (-5862970419234463694417745086015624761020372285270020874491963714387531017236148081359341481846893334426055203095096234347206715239655623773297677312931684625 : Int) * 40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127 * 227885084821547173617623703044445111021309775918172934763228349230451946979475619833615892366723948348369066028763454908073065196059444337540154708918796288 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082E0LogY) * q11EdgeS003G003082E0LogP6) / ((1 : Rat) - (q11EdgeS003G003082E0LogY ^ 2))))) = N3.frac (-5862970419234463694417745086015624761020372285270020874491963714387531017236148081359341481846893334426055203095096234347206715239655623773297677312931684625) (17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G003082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8367133870725217994955551688395630621262003300523431766876498647091293295583545077890598159903404246723374406916993154488385210083283049578948932927488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5862970419234463694417745086015624761020372285270020874491963714387531017236148081359341481846893334426055203095096234347206715239655623773297677312931684625 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176) * (8367133870725217994955551688395630621262003300523431766876498647091293295583545077890598159903404246723374406916993154488385210083283049578948932927488000000000000000000000 : Int) = (14603283602245674246688825370064737949073794076133319753970296391263625460492569405896289005808858787798947299255243014149893986209445808678825797958269578655766199164210363 : Int) * 17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082E0LogY) * q11EdgeS003G003082E0LogP6) / ((1 : Rat) - (q11EdgeS003G003082E0LogY ^ 2))))) + ((q11EdgeS003G003082E0LogK : Rat) * L2.lo)) = N3.frac (14603283602245674246688825370064737949073794076133319753970296391263625460492569405896289005808858787798947299255243014149893986209445808678825797958269578655766199164210363) (8367133870725217994955551688395630621262003300523431766876498647091293295583545077890598159903404246723374406916993154488385210083283049578948932927488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (227885084821547173617623703044445111021309775918172934763228349230451946979475619833615892366723948348369066028763454908073065196059444337540154708918796288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13547444868901987347299481432937496140813496307534801031292127525118757151767563303078110598754373648074987310392388939076361133063000 : Int) * 227885084821547173617623703044445111021309775918172934763228349230451946979475619833615892366723948348369066028763454908073065196059444337540154708918796288 + (32815520751197113445259763172091268472935437019569992589430176650076993080934794701118608080618336260033181517528603219034266658127307891845703125 : Int) * 40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127) * (17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176 : Int) = (-5862970414180873498733389615445621232518316940437963573478184855615283813124291146895383097874627690010831419049986280647801819508378558421692261968693403375 : Int) * 40545841285259721571067802582378877156392830970840230305832546456375184169434035655086750388395572467348303904531094281607646578557127 * 227885084821547173617623703044445111021309775918172934763228349230451946979475619833615892366723948348369066028763454908073065196059444337540154708918796288 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082E0LogY) * q11EdgeS003G003082E0LogP6) / ((1 : Rat) - (q11EdgeS003G003082E0LogY ^ 2))))) = N3.frac (-5862970414180873498733389615445621232518316940437963573478184855615283813124291146895383097874627690010831419049986280647801819508378558421692261968693403375) (17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (787209777526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5862970414180873498733389615445621232518316940437963573478184855615283813124291146895383097874627690010831419049986280647801819508378558421692261968693403375 : Int) * 787209777526 + (1 : Int) * 17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176) * (17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176 : Int) = (-5862970414158583186757837985235854582676409532659671261625562171608287478393727037236029996310737062303813910997703529529589959520590084007813330086105423599 : Int) * 17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176 * 787209777526 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082E0LogY) * q11EdgeS003G003082E0LogP6) / ((1 : Rat) - (q11EdgeS003G003082E0LogY ^ 2))))) + ((q11EdgeS003G003082E0LogUp - q11EdgeS003G003082E0LogDown) / q11EdgeS003G003082E0LogDown)) = N3.frac (-5862970414158583186757837985235854582676409532659671261625562171608287478393727037236029996310737062303813910997703529529589959520590084007813330086105423599) (17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G003082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8367133870725217994955551688395630621262003300523431766876498647091293295583545077890598159903404246723374406916993154488385210083283049578948932927488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5862970414158583186757837985235854582676409532659671261625562171608287478393727037236029996310737062303813910997703529529589959520590084007813330086105423599 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176) * (8367133870725217994955551688395630621262003300523431766876498647091293295583545077890598159903404246723374406916993154488385210083283049578948932927488000000000000000000000 : Int) = (14603283604666042683365112332275177428639239894087200270743674811624353479621715406184082110594975931574795002823752085922512284726534650045235683978508451502356134341899077 : Int) * 17547151531259132368557025134422273548640852745699315976768582890744799917419622727188423712237744022824418084214786027921626020096577213990591912586747314176 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082E0LogY) * q11EdgeS003G003082E0LogP6) / ((1 : Rat) - (q11EdgeS003G003082E0LogY ^ 2))))) + ((q11EdgeS003G003082E0LogUp - q11EdgeS003G003082E0LogDown) / q11EdgeS003G003082E0LogDown)) + ((q11EdgeS003G003082E0LogK : Rat) * L2.hi)) = N3.frac (14603283604666042683365112332275177428639239894087200270743674811624353479621715406184082110594975931574795002823752085922512284726534650045235683978508451502356134341899077) (8367133870725217994955551688395630621262003300523431766876498647091293295583545077890598159903404246723374406916993154488385210083283049578948932927488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8367133870725217994955551688395630621262003300523431766876498647091293295583545077890598159903404246723374406916993154488385210083283049578948932927488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1918994051303 : Int) * 8367133870725217994955551688395630621262003300523431766876498647091293295583545077890598159903404246723374406916993154488385210083283049578948932927488000000000000000000000 ≤ (14603283602245674246688825370064737949073794076133319753970296391263625460492569405896289005808858787798947299255243014149893986209445808678825797958269578655766199164210363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2172269203880208863532546705912591904354727879556843070128037415713119705482320727600318732719496946825679423618445078794951820940599954370068697106295611521546943817842688 rfl
  have hInt115 : (14603283602245674246688825370064737949073794076133319753970296391263625460492569405896289005808858787798947299255243014149893986209445808678825797958269578655766199164210363 : Int) * 1099511627776 < ((1918994051303 : Int)+1) * 8367133870725217994955551688395630621262003300523431766876498647091293295583545077890598159903404246723374406916993154488385210083283049578948932927488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6194864666845009131423004982483038716907275420966588696748461231378173590101224350290279427183907299897694983298548075693433389142683095208880235821192388478453056182157311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082E0LogY) * q11EdgeS003G003082E0LogP6) / ((1 : Rat) - (q11EdgeS003G003082E0LogY ^ 2))))) + ((q11EdgeS003G003082E0LogK : Rat) * L2.lo))) = N3.frac (1918994051303) 1099511627776 := root129_rdn_cert (1918994051303 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8367133870725217994955551688395630621262003300523431766876498647091293295583545077890598159903404246723374406916993154488385210083283049578948932927488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1918994051622 : Int)-1) * 8367133870725217994955551688395630621262003300523431766876498647091293295583545077890598159903404246723374406916993154488385210083283049578948932927488000000000000000000000 < (14603283604666042683365112332275177428639239894087200270743674811624353479621715406184082110594975931574795002823752085922512284726534650045235683978508451502356134341899077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2646937940857543467353621033439674764640611006414919477057113057781236451106147064482700963039081913675551462148981099536293938043768015595777590070697969520388671381962751 rfl
  have hInt119 : (14603283604666042683365112332275177428639239894087200270743674811624353479621715406184082110594975931574795002823752085922512284726534650045235683978508451502356134341899077 : Int) * 1099511627776 ≤ (1918994051622 : Int) * 8367133870725217994955551688395630621262003300523431766876498647091293295583545077890598159903404246723374406916993154488385210083283049578948932927488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5720195929867674527601930654955955856621392294108512289819385589310056844477398013407897196864322333047822944768012054952091272039515033983171342856790030479611328618037248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082E0LogY) * q11EdgeS003G003082E0LogP6) / ((1 : Rat) - (q11EdgeS003G003082E0LogY ^ 2))))) + ((q11EdgeS003G003082E0LogUp - q11EdgeS003G003082E0LogDown) / q11EdgeS003G003082E0LogDown)) + ((q11EdgeS003G003082E0LogK : Rat) * L2.hi))) = N3.frac (1918994051622) 1099511627776 := root129_rup_cert (1918994051622 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G003082E0LogPositive.lo = N3.frac (1918994051303) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G003082E0LogPositive.hi = N3.frac (959497025811) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1918994051303 : Int) * 1099511627776 = (1918994051303 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082E0LogY) * q11EdgeS003G003082E0LogP6) / ((1 : Rat) - (q11EdgeS003G003082E0LogY ^ 2))))) + ((q11EdgeS003G003082E0LogK : Rat) * L2.lo))) = q11EdgeS003G003082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1918994051622 : Int) * 549755813888 = (959497025811 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G003082E0LogY * q11EdgeS003G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082E0LogY) * q11EdgeS003G003082E0LogP6) / ((1 : Rat) - (q11EdgeS003G003082E0LogY ^ 2))))) + ((q11EdgeS003G003082E0LogUp - q11EdgeS003G003082E0LogDown) / q11EdgeS003G003082E0LogDown)) + ((q11EdgeS003G003082E0LogK : Rat) * L2.hi))) = q11EdgeS003G003082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G003082E0LogValue : QI := ⟨((1918994051303 : Rat) / 1099511627776), ((959497025811 : Rat) / 549755813888)⟩
theorem q11EdgeS003G003082E0LogValue_exact : logI q11EdgeS003G003082E0LogArgument = q11EdgeS003G003082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082E0LogArgument q11EdgeS003G003082E0LogK q11EdgeS003G003082E0LogPositive q11EdgeS003G003082E0LogValue q11EdgeS003G003082E0LogK_exact q11EdgeS003G003082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082E0LogArgument = N3.frac (569489584506148437582356679339236465010961) (99427185411370758423280913475174025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt7 : (0 : Int) * 99427185411370758423280913475174025000000 < (569489584506148437582356679339236465010961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569489584506148437582356679339236465010960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082E0LogPositive.lo = N3.frac (1918994051303) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G003082E0LogPositive.hi = N3.frac (959497025811) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G003082E0LogValue.lo = N3.frac (1918994051303) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G003082E0LogValue.hi = N3.frac (959497025811) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1918994051303 : Int) * 1099511627776 = (1918994051303 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G003082E0LogPositive.lo = q11EdgeS003G003082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (959497025811 : Int) * 549755813888 = (959497025811 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G003082E0LogPositive.hi = q11EdgeS003G003082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082E0AtanMagnitude : Rat := ((751576320960960644969 : Rat) / 67989839512500000000)
def q11EdgeS003G003082E0AtanReduced : Rat := ((67989839512500000000 : Rat) / 751576320960960644969)
def q11EdgeS003G003082E0AtanRatio : Rat := ((67989839512500000000 : Rat) / 751576320960960644969)
def q11EdgeS003G003082E0AtanDown : Rat := ((24866276727 : Rat) / 274877906944)
def q11EdgeS003G003082E0AtanUp : Rat := ((99465106909 : Rat) / 1099511627776)
def q11EdgeS003G003082E0AtanIndex : Nat := 0
theorem q11EdgeS003G003082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082E0AtanArgument = q11EdgeS003G003082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082E0AtanArgument = N3.frac (751576320960960644969) (67989839512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (0 : Int) * 67989839512500000000 ≤ (751576320960960644969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751576320960960644969 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082E0AtanMagnitude = N3.frac (751576320960960644969) (67989839512500000000) := rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751576320960960644969 : Int) * 67989839512500000000 = (751576320960960644969 : Int) * 67989839512500000000 := rfl
  have hBridge11 : q11EdgeS003G003082E0AtanArgument = q11EdgeS003G003082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082E0AtanMagnitude = q11EdgeS003G003082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G003082E0AtanMagnitude = N3.frac (751576320960960644969) (67989839512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (1 : Int) * 67989839512500000000 < (751576320960960644969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 683586481448460644968 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751576320960960644969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751576320960960644969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 67989839512500000000 * (751576320960960644969 : Int) = (67989839512500000000 : Int) * 1 * (751576320960960644969 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082E0AtanMagnitude) = N3.frac (67989839512500000000) (751576320960960644969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082E0AtanReduced = N3.frac (67989839512500000000) (751576320960960644969) := rfl
  have hInt14 : (751576320960960644969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751576320960960644969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (67989839512500000000 : Int) * 751576320960960644969 = (67989839512500000000 : Int) * 751576320960960644969 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082E0AtanMagnitude) = q11EdgeS003G003082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082E0AtanIndex_exact : atIdx q11EdgeS003G003082E0AtanReduced = q11EdgeS003G003082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G003082E0AtanReduced = N3.frac (67989839512500000000) (751576320960960644969) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751576320960960644969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751576320960960644968 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (67989839512500000000 : Int) * 8 < (1 : Int) * 751576320960960644969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207657604860960644968 rfl
  have hBridge13 : q11EdgeS003G003082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G003082E0AtanIndex]
theorem q11EdgeS003G003082E0AtanRatio_exact : (q11EdgeS003G003082E0AtanReduced - (q11EdgeS003G003082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082E0AtanReduced * ((q11EdgeS003G003082E0AtanIndex : Rat) / 4)) = q11EdgeS003G003082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G003082E0AtanReduced = N3.frac (67989839512500000000) (751576320960960644969) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G003082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G003082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G003082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751576320960960644969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751576320960960644969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((67989839512500000000 : Int) * 1 - (0 : Int) * 751576320960960644969) * (751576320960960644969 : Int) = (67989839512500000000 : Int) * 751576320960960644969 * 1 := rfl
  have hBridge16 : (q11EdgeS003G003082E0AtanReduced - ((q11EdgeS003G003082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (67989839512500000000) (751576320960960644969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751576320960960644969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67989839512500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751576320960960644969 * 1 := rfl
  have hBridge22 : (q11EdgeS003G003082E0AtanReduced * ((q11EdgeS003G003082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082E0AtanReduced * ((q11EdgeS003G003082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751576320960960644969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751576320960960644969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (67989839512500000000 : Int) * 1 * (751576320960960644969 : Int) = (67989839512500000000 : Int) * 751576320960960644969 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082E0AtanReduced - ((q11EdgeS003G003082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082E0AtanReduced * ((q11EdgeS003G003082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (67989839512500000000) (751576320960960644969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082E0AtanRatio = N3.frac (67989839512500000000) (751576320960960644969) := rfl
  have hInt35 : (751576320960960644969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751576320960960644969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (67989839512500000000 : Int) * 751576320960960644969 = (67989839512500000000 : Int) * 751576320960960644969 := rfl
  have hBridge38 : ((q11EdgeS003G003082E0AtanReduced - ((q11EdgeS003G003082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082E0AtanReduced * ((q11EdgeS003G003082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082E0AtanDown_exact : rdn q11EdgeS003G003082E0AtanRatio = q11EdgeS003G003082E0AtanDown := by
  have hBridge1 : q11EdgeS003G003082E0AtanRatio = N3.frac (67989839512500000000) (751576320960960644969) := rfl
  have hInt2 : 0 < (751576320960960644969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99465106908 : Int) * 751576320960960644969 ≤ (67989839512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 714605452977782654148 rfl
  have hInt4 : (67989839512500000000 : Int) * 1099511627776 < ((99465106908 : Int)+1) * 751576320960960644969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36970867983177990820 rfl
  have hBridge5 : (rdn q11EdgeS003G003082E0AtanRatio) = N3.frac (99465106908) 1099511627776 := root129_rdn_cert (99465106908 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99465106908 : Int) * 274877906944 = (24866276727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082E0AtanRatio) = q11EdgeS003G003082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082E0AtanUp_exact : rup q11EdgeS003G003082E0AtanRatio = q11EdgeS003G003082E0AtanUp := by
  have hBridge1 : q11EdgeS003G003082E0AtanRatio = N3.frac (67989839512500000000) (751576320960960644969) := rfl
  have hInt2 : 0 < (751576320960960644969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99465106909 : Int)-1) * 751576320960960644969 < (67989839512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 714605452977782654147 rfl
  have hInt4 : (67989839512500000000 : Int) * 1099511627776 ≤ (99465106909 : Int) * 751576320960960644969 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36970867983177990821 rfl
  have hBridge5 : (rup q11EdgeS003G003082E0AtanRatio) = N3.frac (99465106909) 1099511627776 := root129_rup_cert (99465106909 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082E0AtanUp = N3.frac (99465106909) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99465106909 : Int) * 1099511627776 = (99465106909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082E0AtanRatio) = q11EdgeS003G003082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082E0AtanH0 : Rat := ((945537094779140507583342631195978282827729350058470268012135030404146719427413366398522538563827743801536572176197677 : Rat) / (385 * 2 ^ 380))
def q11EdgeS003G003082E0AtanH1 : Rat := ((12486886466839197576177991700683215581039437916490514632466266123089192962339764342311403232681 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS003G003082E0AtanH2 : Rat := ((33021729044963899264638773512633302583420499773671459382410668875573517 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G003082E0AtanH3 : Rat := ((62401860770596619087460667052822648904406116711 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G003082E0AtanH4 : Rat := ((825571515520683881117735 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G003082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082E0AtanP1 : Rat := ((618331718263741832529 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G003082E0AtanP2 : Rat := ((382334113810991404901809463869755082535841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G003082E0AtanP3 : Rat := ((236409309543595342491031588174316049732622583351252349662171889 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G003082E0AtanP4 : Rat := ((146179374583636128545221405751907377318865323056876243424336804523693590075049577281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G003082E0AtanP5 : Rat := ((90387343861018878180866911427599670793493741847535090375928515886865704238272158501419000910617745173649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G003082E0AtanP6 : Rat := ((55889361638879479883342129292867190183750877301708025502595303930894982826839955595674737410710428561535238344506132581828321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G003082E0AtanH6_exact : hsum (-q11EdgeS003G003082E0AtanDown ^ 2) 6 0 = q11EdgeS003G003082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24866276727 : Int) * (24866276727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0AtanDown ^ 2) = (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) := pow_two q11EdgeS003G003082E0AtanDown
  have hBridge8 : (q11EdgeS003G003082E0AtanDown ^ 2) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E0AtanDown ^ 2)) = N3.frac (-618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082E0AtanH5_exact : hsum (-q11EdgeS003G003082E0AtanDown ^ 2) 5 1 = q11EdgeS003G003082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24866276727 : Int) * (24866276727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0AtanDown ^ 2) = (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) := pow_two q11EdgeS003G003082E0AtanDown
  have hBridge8 : (q11EdgeS003G003082E0AtanDown ^ 2) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E0AtanDown ^ 2)) = N3.frac (-618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-618331718263741832529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH6)) = q11EdgeS003G003082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082E0AtanDown ^ 2) 5 0 q11EdgeS003G003082E0AtanH6 q11EdgeS003G003082E0AtanH5 q11EdgeS003G003082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fd004890226f9a8c : q11EdgeS003G003082E0AtanH4 = N3.frac (825571515520683881117735) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanH4_exact : hsum (-q11EdgeS003G003082E0AtanDown ^ 2) 4 2 = q11EdgeS003G003082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24866276727 : Int) * (24866276727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0AtanDown ^ 2) = (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) := pow_two q11EdgeS003G003082E0AtanDown
  have hBridge8 : (q11EdgeS003G003082E0AtanDown ^ 2) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E0AtanDown ^ 2)) = N3.frac (-618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E0AtanH4 = N3.frac (825571515520683881117735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fd004890226f9a8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-618331718263741832529 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-618331718263741832529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH5) = N3.frac (-618331718263741832529) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-618331718263741832529 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825571515520683881117735 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH5)) = N3.frac (825571515520683881117735) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825571515520683881117735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825571515520683881117735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH5)) = q11EdgeS003G003082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082E0AtanDown ^ 2) 4 1 q11EdgeS003G003082E0AtanH5 q11EdgeS003G003082E0AtanH4 q11EdgeS003G003082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5dc5e2950f66062d : q11EdgeS003G003082E0AtanH3 = N3.frac (62401860770596619087460667052822648904406116711) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanH3_exact : hsum (-q11EdgeS003G003082E0AtanDown ^ 2) 3 3 = q11EdgeS003G003082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24866276727 : Int) * (24866276727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0AtanDown ^ 2) = (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) := pow_two q11EdgeS003G003082E0AtanDown
  have hBridge8 : (q11EdgeS003G003082E0AtanDown ^ 2) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E0AtanDown ^ 2)) = N3.frac (-618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E0AtanH3 = N3.frac (62401860770596619087460667052822648904406116711) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5dc5e2950f66062d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082E0AtanH4 = N3.frac (825571515520683881117735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fd004890226f9a8c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-618331718263741832529 : Int) * (825571515520683881117735 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-56719672637945097014845086136448156633533535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH4) = N3.frac (-56719672637945097014845086136448156633533535) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-56719672637945097014845086136448156633533535 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62401860770596619087460667052822648904406116711 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH4)) = N3.frac (62401860770596619087460667052822648904406116711) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62401860770596619087460667052822648904406116711 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62401860770596619087460667052822648904406116711 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH4)) = q11EdgeS003G003082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082E0AtanDown ^ 2) 3 2 q11EdgeS003G003082E0AtanH4 q11EdgeS003G003082E0AtanH3 q11EdgeS003G003082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eb3ce8dcff7b694e : q11EdgeS003G003082E0AtanH2 = N3.frac (33021729044963899264638773512633302583420499773671459382410668875573517) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanH2_exact : hsum (-q11EdgeS003G003082E0AtanDown ^ 2) 2 4 = q11EdgeS003G003082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24866276727 : Int) * (24866276727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0AtanDown ^ 2) = (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) := pow_two q11EdgeS003G003082E0AtanDown
  have hBridge8 : (q11EdgeS003G003082E0AtanDown ^ 2) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E0AtanDown ^ 2)) = N3.frac (-618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E0AtanH2 = N3.frac (33021729044963899264638773512633302583420499773671459382410668875573517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_eb3ce8dcff7b694e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082E0AtanH3 = N3.frac (62401860770596619087460667052822648904406116711) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5dc5e2950f66062d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-618331718263741832529 : Int) * (62401860770596619087460667052822648904406116711 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-38585049793137792478197814914976481300092430979705182861795790292119 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH3) = N3.frac (-38585049793137792478197814914976481300092430979705182861795790292119) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-38585049793137792478197814914976481300092430979705182861795790292119 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33021729044963899264638773512633302583420499773671459382410668875573517 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH3)) = N3.frac (33021729044963899264638773512633302583420499773671459382410668875573517) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33021729044963899264638773512633302583420499773671459382410668875573517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33021729044963899264638773512633302583420499773671459382410668875573517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH3)) = q11EdgeS003G003082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082E0AtanDown ^ 2) 2 3 q11EdgeS003G003082E0AtanH3 q11EdgeS003G003082E0AtanH2 q11EdgeS003G003082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0f40a1a9460afd87 : q11EdgeS003G003082E0AtanH1 = N3.frac (12486886466839197576177991700683215581039437916490514632466266123089192962339764342311403232681) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanH1_exact : hsum (-q11EdgeS003G003082E0AtanDown ^ 2) 1 5 = q11EdgeS003G003082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24866276727 : Int) * (24866276727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0AtanDown ^ 2) = (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) := pow_two q11EdgeS003G003082E0AtanDown
  have hBridge8 : (q11EdgeS003G003082E0AtanDown ^ 2) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E0AtanDown ^ 2)) = N3.frac (-618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E0AtanH1 = N3.frac (12486886466839197576177991700683215581039437916490514632466266123089192962339764342311403232681) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0f40a1a9460afd87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082E0AtanH2 = N3.frac (33021729044963899264638773512633302583420499773671459382410668875573517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_eb3ce8dcff7b694e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-618331718263741832529 : Int) * (33021729044963899264638773512633302583420499773671459382410668875573517 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-20418382460412238411877913306184630345869129497217557150786348311265281400796589259441534493 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH2) = N3.frac (-20418382460412238411877913306184630345869129497217557150786348311265281400796589259441534493) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-20418382460412238411877913306184630345869129497217557150786348311265281400796589259441534493 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12486886466839197576177991700683215581039437916490514632466266123089192962339764342311403232681 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH2)) = N3.frac (12486886466839197576177991700683215581039437916490514632466266123089192962339764342311403232681) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12486886466839197576177991700683215581039437916490514632466266123089192962339764342311403232681 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12486886466839197576177991700683215581039437916490514632466266123089192962339764342311403232681 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH2)) = q11EdgeS003G003082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082E0AtanDown ^ 2) 1 4 q11EdgeS003G003082E0AtanH2 q11EdgeS003G003082E0AtanH1 q11EdgeS003G003082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_34232fff32379c03 : q11EdgeS003G003082E0AtanH0 = N3.frac (945537094779140507583342631195978282827729350058470268012135030404146719427413366398522538563827743801536572176197677) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanH0_exact : hsum (-q11EdgeS003G003082E0AtanDown ^ 2) 0 6 = q11EdgeS003G003082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24866276727 : Int) * (24866276727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E0AtanDown ^ 2) = (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) := pow_two q11EdgeS003G003082E0AtanDown
  have hBridge8 : (q11EdgeS003G003082E0AtanDown ^ 2) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E0AtanDown ^ 2)) = N3.frac (-618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E0AtanH0 = N3.frac (945537094779140507583342631195978282827729350058470268012135030404146719427413366398522538563827743801536572176197677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_34232fff32379c03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082E0AtanH1 = N3.frac (12486886466839197576177991700683215581039437916490514632466266123089192962339764342311403232681) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0f40a1a9460afd87
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-618331718263741832529 : Int) * (12486886466839197576177991700683215581039437916490514632466266123089192962339764342311403232681 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-2573679321601648462121771213727424357001876137104542435370779635515960699238263938633243194340538805372913840560083 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH1) = N3.frac (-2573679321601648462121771213727424357001876137104542435370779635515960699238263938633243194340538805372913840560083) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-2573679321601648462121771213727424357001876137104542435370779635515960699238263938633243194340538805372913840560083 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (945537094779140507583342631195978282827729350058470268012135030404146719427413366398522538563827743801536572176197677 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH1)) = N3.frac (945537094779140507583342631195978282827729350058470268012135030404146719427413366398522538563827743801536572176197677) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (945537094779140507583342631195978282827729350058470268012135030404146719427413366398522538563827743801536572176197677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (945537094779140507583342631195978282827729350058470268012135030404146719427413366398522538563827743801536572176197677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082E0AtanDown ^ 2)) * q11EdgeS003G003082E0AtanH1)) = q11EdgeS003G003082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082E0AtanDown ^ 2) 0 5 q11EdgeS003G003082E0AtanH1 q11EdgeS003G003082E0AtanH0 q11EdgeS003G003082E0AtanH1_exact hBridge33
theorem q11EdgeS003G003082E0AtanP0_exact : (q11EdgeS003G003082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G003082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fcc5f3519af4e0c3 : q11EdgeS003G003082E0AtanP1 = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanP1_exact : (q11EdgeS003G003082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G003082E0AtanP1 = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fcc5f3519af4e0c3
  have hBridge2 : q11EdgeS003G003082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24866276727 : Int) * (24866276727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E0AtanDown ^ 2) = (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) := pow_two q11EdgeS003G003082E0AtanDown
  have hBridge10 : (q11EdgeS003G003082E0AtanDown ^ 2) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (618331718263741832529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E0AtanP0 * (q11EdgeS003G003082E0AtanDown ^ 2)) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (618331718263741832529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (618331718263741832529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082E0AtanP0 * (q11EdgeS003G003082E0AtanDown ^ 2)) = q11EdgeS003G003082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E0AtanDown ^ 2) 0 q11EdgeS003G003082E0AtanP0 q11EdgeS003G003082E0AtanP1 q11EdgeS003G003082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3fbd8e8d390859b1 : q11EdgeS003G003082E0AtanP2 = N3.frac (382334113810991404901809463869755082535841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanP2_exact : (q11EdgeS003G003082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G003082E0AtanP2 = N3.frac (382334113810991404901809463869755082535841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3fbd8e8d390859b1
  have hBridge2 : q11EdgeS003G003082E0AtanP1 = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fcc5f3519af4e0c3
  have hBridge3 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24866276727 : Int) * (24866276727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E0AtanDown ^ 2) = (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) := pow_two q11EdgeS003G003082E0AtanDown
  have hBridge10 : (q11EdgeS003G003082E0AtanDown ^ 2) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (618331718263741832529 : Int) * (618331718263741832529 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (382334113810991404901809463869755082535841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E0AtanP1 * (q11EdgeS003G003082E0AtanDown ^ 2)) = N3.frac (382334113810991404901809463869755082535841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (382334113810991404901809463869755082535841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (382334113810991404901809463869755082535841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082E0AtanP1 * (q11EdgeS003G003082E0AtanDown ^ 2)) = q11EdgeS003G003082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E0AtanDown ^ 2) 1 q11EdgeS003G003082E0AtanP1 q11EdgeS003G003082E0AtanP2 q11EdgeS003G003082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3e74facb14a4d6c5 : q11EdgeS003G003082E0AtanP3 = N3.frac (236409309543595342491031588174316049732622583351252349662171889) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanP3_exact : (q11EdgeS003G003082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G003082E0AtanP3 = N3.frac (236409309543595342491031588174316049732622583351252349662171889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3e74facb14a4d6c5
  have hBridge2 : q11EdgeS003G003082E0AtanP2 = N3.frac (382334113810991404901809463869755082535841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3fbd8e8d390859b1
  have hBridge3 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24866276727 : Int) * (24866276727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E0AtanDown ^ 2) = (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) := pow_two q11EdgeS003G003082E0AtanDown
  have hBridge10 : (q11EdgeS003G003082E0AtanDown ^ 2) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (382334113810991404901809463869755082535841 : Int) * (618331718263741832529 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (236409309543595342491031588174316049732622583351252349662171889 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E0AtanP2 * (q11EdgeS003G003082E0AtanDown ^ 2)) = N3.frac (236409309543595342491031588174316049732622583351252349662171889) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (236409309543595342491031588174316049732622583351252349662171889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (236409309543595342491031588174316049732622583351252349662171889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082E0AtanP2 * (q11EdgeS003G003082E0AtanDown ^ 2)) = q11EdgeS003G003082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E0AtanDown ^ 2) 2 q11EdgeS003G003082E0AtanP2 q11EdgeS003G003082E0AtanP3 q11EdgeS003G003082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_30e88ce8f7a91d15 : q11EdgeS003G003082E0AtanP4 = N3.frac (146179374583636128545221405751907377318865323056876243424336804523693590075049577281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanP4_exact : (q11EdgeS003G003082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G003082E0AtanP4 = N3.frac (146179374583636128545221405751907377318865323056876243424336804523693590075049577281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_30e88ce8f7a91d15
  have hBridge2 : q11EdgeS003G003082E0AtanP3 = N3.frac (236409309543595342491031588174316049732622583351252349662171889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3e74facb14a4d6c5
  have hBridge3 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24866276727 : Int) * (24866276727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E0AtanDown ^ 2) = (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) := pow_two q11EdgeS003G003082E0AtanDown
  have hBridge10 : (q11EdgeS003G003082E0AtanDown ^ 2) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (236409309543595342491031588174316049732622583351252349662171889 : Int) * (618331718263741832529 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (146179374583636128545221405751907377318865323056876243424336804523693590075049577281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E0AtanP3 * (q11EdgeS003G003082E0AtanDown ^ 2)) = N3.frac (146179374583636128545221405751907377318865323056876243424336804523693590075049577281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146179374583636128545221405751907377318865323056876243424336804523693590075049577281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (146179374583636128545221405751907377318865323056876243424336804523693590075049577281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082E0AtanP3 * (q11EdgeS003G003082E0AtanDown ^ 2)) = q11EdgeS003G003082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E0AtanDown ^ 2) 3 q11EdgeS003G003082E0AtanP3 q11EdgeS003G003082E0AtanP4 q11EdgeS003G003082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c0335d2f5318128 : q11EdgeS003G003082E0AtanP5 = N3.frac (90387343861018878180866911427599670793493741847535090375928515886865704238272158501419000910617745173649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanP5_exact : (q11EdgeS003G003082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G003082E0AtanP5 = N3.frac (90387343861018878180866911427599670793493741847535090375928515886865704238272158501419000910617745173649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2c0335d2f5318128
  have hBridge2 : q11EdgeS003G003082E0AtanP4 = N3.frac (146179374583636128545221405751907377318865323056876243424336804523693590075049577281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_30e88ce8f7a91d15
  have hBridge3 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24866276727 : Int) * (24866276727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E0AtanDown ^ 2) = (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) := pow_two q11EdgeS003G003082E0AtanDown
  have hBridge10 : (q11EdgeS003G003082E0AtanDown ^ 2) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146179374583636128545221405751907377318865323056876243424336804523693590075049577281 : Int) * (618331718263741832529 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (90387343861018878180866911427599670793493741847535090375928515886865704238272158501419000910617745173649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E0AtanP4 * (q11EdgeS003G003082E0AtanDown ^ 2)) = N3.frac (90387343861018878180866911427599670793493741847535090375928515886865704238272158501419000910617745173649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90387343861018878180866911427599670793493741847535090375928515886865704238272158501419000910617745173649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (90387343861018878180866911427599670793493741847535090375928515886865704238272158501419000910617745173649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082E0AtanP4 * (q11EdgeS003G003082E0AtanDown ^ 2)) = q11EdgeS003G003082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E0AtanDown ^ 2) 4 q11EdgeS003G003082E0AtanP4 q11EdgeS003G003082E0AtanP5 q11EdgeS003G003082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_385e48eda014fef0 : q11EdgeS003G003082E0AtanP6 = N3.frac (55889361638879479883342129292867190183750877301708025502595303930894982826839955595674737410710428561535238344506132581828321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanP6_exact : (q11EdgeS003G003082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G003082E0AtanP6 = N3.frac (55889361638879479883342129292867190183750877301708025502595303930894982826839955595674737410710428561535238344506132581828321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_385e48eda014fef0
  have hBridge2 : q11EdgeS003G003082E0AtanP5 = N3.frac (90387343861018878180866911427599670793493741847535090375928515886865704238272158501419000910617745173649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2c0335d2f5318128
  have hBridge3 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24866276727 : Int) * (24866276727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (618331718263741832529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E0AtanDown ^ 2) = (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanDown) := pow_two q11EdgeS003G003082E0AtanDown
  have hBridge10 : (q11EdgeS003G003082E0AtanDown ^ 2) = N3.frac (618331718263741832529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90387343861018878180866911427599670793493741847535090375928515886865704238272158501419000910617745173649 : Int) * (618331718263741832529 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (55889361638879479883342129292867190183750877301708025502595303930894982826839955595674737410710428561535238344506132581828321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E0AtanP5 * (q11EdgeS003G003082E0AtanDown ^ 2)) = N3.frac (55889361638879479883342129292867190183750877301708025502595303930894982826839955595674737410710428561535238344506132581828321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55889361638879479883342129292867190183750877301708025502595303930894982826839955595674737410710428561535238344506132581828321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (55889361638879479883342129292867190183750877301708025502595303930894982826839955595674737410710428561535238344506132581828321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082E0AtanP5 * (q11EdgeS003G003082E0AtanDown ^ 2)) = q11EdgeS003G003082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E0AtanDown ^ 2) 5 q11EdgeS003G003082E0AtanP5 q11EdgeS003G003082E0AtanP6 q11EdgeS003G003082E0AtanP5_exact hBridge19
def q11EdgeS003G003082E0AtanSeries : QI := ⟨((23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177 : Rat) / (5005 * 2 ^ 494)), ((23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G003082E0AtanShifted : QI := ⟨((23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177 : Rat) / (5005 * 2 ^ 494)), ((23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G003082E0AtanPositive : QI := ⟨((7229089128218094973055448532580625213332057113529764140292772887809175695585972490596428771729738933801106902617665008780546819457398183094119290901716872368747962757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7229089128222556091694487069515399891221581848088710864757667342443360361521521405188753304961090873389183675249160618282453049986625250485812730150213590167803403899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS003G003082E0AtanValue : QI := ⟨((1627913720725 : Rat) / 1099511627776), ((1627913720727 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6774092a20793c80 : q11EdgeS003G003082E0AtanSeries.lo = N3.frac (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34d85f0743a5c966 : q11EdgeS003G003082E0AtanSeries.hi = N3.frac (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanSeries_exact : atser q11EdgeS003G003082E0AtanRatio = q11EdgeS003G003082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082E0AtanRatio q11EdgeS003G003082E0AtanDown q11EdgeS003G003082E0AtanUp q11EdgeS003G003082E0AtanH0 q11EdgeS003G003082E0AtanP6 q11EdgeS003G003082E0AtanSeries
    q11EdgeS003G003082E0AtanDown_exact q11EdgeS003G003082E0AtanUp_exact q11EdgeS003G003082E0AtanH0_exact q11EdgeS003G003082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082E0AtanDown = N3.frac (24866276727) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G003082E0AtanUp = N3.frac (99465106909) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082E0AtanH0 = N3.frac (945537094779140507583342631195978282827729350058470268012135030404146719427413366398522538563827743801536572176197677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_34232fff32379c03
  have hBridge7 : q11EdgeS003G003082E0AtanP6 = N3.frac (55889361638879479883342129292867190183750877301708025502595303930894982826839955595674737410710428561535238344506132581828321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_385e48eda014fef0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (24866276727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24866276727 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G003082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (24866276727 : Int) * (945537094779140507583342631195978282827729350058470268012135030404146719427413366398522538563827743801536572176197677 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (23511987054421734808782639882975498950276590087613775314691605860120070973591287758684304807874669829729067371544340038936563179 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanH0) = N3.frac (23511987054421734808782639882975498950276590087613775314691605860120070973591287758684304807874669829729067371544340038936563179) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24866276727 : Int) * (55889361638879479883342129292867190183750877301708025502595303930894982826839955595674737410710428561535238344506132581828321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1389760332607755388981015064613848378368087293813294831904308084236305527748115058782440144737784970275899784636390852928294001591785367 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanP6) = N3.frac (1389760332607755388981015064613848378368087293813294831904308084236305527748115058782440144737784970275899784636390852928294001591785367) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1389760332607755388981015064613848378368087293813294831904308084236305527748115058782440144737784970275899784636390852928294001591785367 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1389760332607755388981015064613848378368087293813294831904308084236305527748115058782440144737784970275899784636390852928294001591785367 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanP6) / (13 : Rat)) = N3.frac (1389760332607755388981015064613848378368087293813294831904308084236305527748115058782440144737784970275899784636390852928294001591785367) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((23511987054421734808782639882975498950276590087613775314691605860120070973591287758684304807874669829729067371544340038936563179 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1389760332607755388981015064613848378368087293813294831904308084236305527748115058782440144737784970275899784636390852928294001591785367 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanH0) - ((q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanP6) / (13 : Rat))) = N3.frac (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((23511987054421734808782639882975498950276590087613775314691605860120070973591287758684304807874669829729067371544340038936563179 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1389760332607755388981015064613848378368087293813294831904308084236305527748115058782440144737784970275899784636390852928294001591785367 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23094701679185504108534836520741547290360655857822490626314683603293859055256137910482213737503506611252033018959046448014249387203307879863578938079767 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanH0) + ((q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanP6) / (13 : Rat))) = N3.frac (23094701679185504108534836520741547290360655857822490626314683603293859055256137910482213737503506611252033018959046448014249387203307879863578938079767) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((99465106909 : Int) * 274877906944 - (24866276727 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G003082E0AtanUp - q11EdgeS003G003082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((23094701679185504108534836520741547290360655857822490626314683603293859055256137910482213737503506611252033018959046448014249387203307879863578938079767 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanH0) + ((q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G003082E0AtanUp - q11EdgeS003G003082E0AtanDown)) = N3.frac (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G003082E0AtanSeries.lo = N3.frac (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6774092a20793c80
  have hBridge52 : q11EdgeS003G003082E0AtanSeries.hi = N3.frac (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34d85f0743a5c966
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanH0) - ((q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanP6) / (13 : Rat))) = q11EdgeS003G003082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanH0) + ((q11EdgeS003G003082E0AtanDown * q11EdgeS003G003082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G003082E0AtanUp - q11EdgeS003G003082E0AtanDown)) = q11EdgeS003G003082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f85d25b2ae1d518b : q11EdgeS003G003082E0AtanShifted.lo = N3.frac (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acee4b88a98e450c : q11EdgeS003G003082E0AtanShifted.hi = N3.frac (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanShifted_exact : atanS q11EdgeS003G003082E0AtanReduced = q11EdgeS003G003082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082E0AtanReduced q11EdgeS003G003082E0AtanRatio q11EdgeS003G003082E0AtanIndex q11EdgeS003G003082E0AtanSeries q11EdgeS003G003082E0AtanShifted
    q11EdgeS003G003082E0AtanIndex_exact q11EdgeS003G003082E0AtanRatio_exact q11EdgeS003G003082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082E0AtanSeries.lo = N3.frac (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6774092a20793c80
  have hBridge5 : q11EdgeS003G003082E0AtanSeries.hi = N3.frac (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34d85f0743a5c966
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G003082E0AtanSeries.lo) = N3.frac (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G003082E0AtanSeries.hi) = N3.frac (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G003082E0AtanShifted.lo = N3.frac (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f85d25b2ae1d518b
  have hBridge17 : q11EdgeS003G003082E0AtanShifted.hi = N3.frac (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_acee4b88a98e450c
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G003082E0AtanSeries.lo) = q11EdgeS003G003082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G003082E0AtanSeries.hi) = q11EdgeS003G003082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G003082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a1ad503cb77ae932 : q11EdgeS003G003082E0AtanPositive.lo = N3.frac (7229089128218094973055448532580625213332057113529764140292772887809175695585972490596428771729738933801106902617665008780546819457398183094119290901716872368747962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0cf08ab707217608 : q11EdgeS003G003082E0AtanPositive.hi = N3.frac (7229089128222556091694487069515399891221581848088710864757667342443360361521521405188753304961090873389183675249160618282453049986625250485812730150213590167803403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E0AtanPositive_exact : atanP q11EdgeS003G003082E0AtanMagnitude = q11EdgeS003G003082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082E0AtanMagnitude q11EdgeS003G003082E0AtanReduced q11EdgeS003G003082E0AtanShifted q11EdgeS003G003082E0AtanPositive
    q11EdgeS003G003082E0AtanReduced_exact q11EdgeS003G003082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082E0AtanMagnitude = N3.frac (751576320960960644969) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (1 : Int) * 67989839512500000000 < (751576320960960644969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 683586481448460644968 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082E0AtanShifted.lo = N3.frac (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f85d25b2ae1d518b
  have hBridge24 : q11EdgeS003G003082E0AtanShifted.hi = N3.frac (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_acee4b88a98e450c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (23094701679418325088701205319922306692503341470266649026970045324363225995857680287250697360303352128616665764279469898935168569318977683457256784689687 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7229089128218094973055448532580625213332057113529764140292772887809175695585972490596428771729738933801106902617665008780546819457398183094119290901716872368747962757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082E0AtanShifted.hi) = N3.frac (7229089128218094973055448532580625213332057113529764140292772887809175695585972490596428771729738933801106902617665008780546819457398183094119290901716872368747962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (23094701679184433993078728549092031908760903194571147199098447366273292738031275955225847688908244132340584924531934005180079366246553093482353263347177 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7229089128222556091694487069515399891221581848088710864757667342443360361521521405188753304961090873389183675249160618282453049986625250485812730150213590167803403899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082E0AtanShifted.lo) = N3.frac (7229089128222556091694487069515399891221581848088710864757667342443360361521521405188753304961090873389183675249160618282453049986625250485812730150213590167803403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082E0AtanPositive.lo = N3.frac (7229089128218094973055448532580625213332057113529764140292772887809175695585972490596428771729738933801106902617665008780546819457398183094119290901716872368747962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a1ad503cb77ae932
  have hBridge46 : q11EdgeS003G003082E0AtanPositive.hi = N3.frac (7229089128222556091694487069515399891221581848088710864757667342443360361521521405188753304961090873389183675249160618282453049986625250485812730150213590167803403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0cf08ab707217608
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7229089128218094973055448532580625213332057113529764140292772887809175695585972490596428771729738933801106902617665008780546819457398183094119290901716872368747962757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7229089128218094973055448532580625213332057113529764140292772887809175695585972490596428771729738933801106902617665008780546819457398183094119290901716872368747962757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082E0AtanShifted.hi) = q11EdgeS003G003082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7229089128222556091694487069515399891221581848088710864757667342443360361521521405188753304961090873389183675249160618282453049986625250485812730150213590167803403899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7229089128222556091694487069515399891221581848088710864757667342443360361521521405188753304961090873389183675249160618282453049986625250485812730150213590167803403899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082E0AtanShifted.lo) = q11EdgeS003G003082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082E0AtanValue_exact : atanI q11EdgeS003G003082E0AtanArgument = q11EdgeS003G003082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082E0AtanArgument q11EdgeS003G003082E0AtanMagnitude q11EdgeS003G003082E0AtanPositive q11EdgeS003G003082E0AtanValue
    q11EdgeS003G003082E0AtanMagnitude_exact q11EdgeS003G003082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082E0AtanArgument = N3.frac (751576320960960644969) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (0 : Int) * 67989839512500000000 ≤ (751576320960960644969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751576320960960644969 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082E0AtanPositive.lo = N3.frac (7229089128218094973055448532580625213332057113529764140292772887809175695585972490596428771729738933801106902617665008780546819457398183094119290901716872368747962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a1ad503cb77ae932
  have hBridge10 : q11EdgeS003G003082E0AtanPositive.hi = N3.frac (7229089128222556091694487069515399891221581848088710864757667342443360361521521405188753304961090873389183675249160618282453049986625250485812730150213590167803403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0cf08ab707217608
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1627913720725 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7229089128218094973055448532580625213332057113529764140292772887809175695585972490596428771729738933801106902617665008780546819457398183094119290901716872368747962757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 964613089350225270401096469152901453717079679229631353906328393133236298094197530789101536114927305869213667890315536712775762848337556635565331245709442032894738432 rfl
  have hInt13 : (7229089128218094973055448532580625213332057113529764140292772887809175695585972490596428771729738933801106902617665008780546819457398183094119290901716872368747962757 : Int) * 1099511627776 < ((1627913720725 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3917996752628381328994182948070472721367837103282300086734321789030821687153592134430314728207815605272953141566759509409635836612549277101304147154290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS003G003082E0AtanPositive.lo) = N3.frac (1627913720725) 1099511627776 := root129_rdn_cert (1627913720725 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1627913720727 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7229089128222556091694487069515399891221581848088710864757667342443360361521521405188753304961090873389183675249160618282453049986625250485812730150213590167803403899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 987055063882734195753420678026944472553997337177164296133846868343343300323154834432861565413291592039431467271412594697122974347154692193088201078469607343075098623 rfl
  have hInt17 : (7229089128222556091694487069515399891221581848088710864757667342443360361521521405188753304961090873389183675249160618282453049986625250485812730150213590167803403899 : Int) * 1099511627776 ≤ (1627913720727 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3895554778095872403641858739196429702530919445334767144506803313820714684924634830786554698909451319102735342185662451425288625113732141543781277321530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS003G003082E0AtanPositive.hi) = N3.frac (1627913720727) 1099511627776 := root129_rup_cert (1627913720727 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082E0AtanValue.lo = N3.frac (1627913720725) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G003082E0AtanValue.hi = N3.frac (1627913720727) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1627913720725 : Int) * 1099511627776 = (1627913720725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082E0AtanPositive.lo) = q11EdgeS003G003082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1627913720727 : Int) * 1099511627776 = (1627913720727 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082E0AtanPositive.hi) = q11EdgeS003G003082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082E0 : EV := ⟨⟨((8641887335 : Rat) / 549755813888), ((17283775051 : Rat) / 1099511627776)⟩, ⟨((1918994051303 : Rat) / 2199023255552), ((959497025811 : Rat) / 1099511627776)⟩, ⟨((1627913720725 : Rat) / 1099511627776), ((1627913720727 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G003082E0AtU_exact : edge q11EdgeS003G003082E0U q11EdgeS003G003082Y = q11EdgeS003G003082E0 := by
  refine q11Edge082_exact q11EdgeS003G003082E0U q11EdgeS003G003082Y q11EdgeS003G003082E0LogArgument q11EdgeS003G003082E0AtanArgument q11EdgeS003G003082E0LogValue q11EdgeS003G003082E0AtanValue q11EdgeS003G003082E0
    q11EdgeS003G003082E0LogArgument_exact q11EdgeS003G003082E0AtanArgument_exact q11EdgeS003G003082E0LogValue_exact q11EdgeS003G003082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082E0U = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge5 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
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
  have hInt17 : 0 < (315320765905721405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315320765905721404999 rfl
  have hInt18 : (0 : Int) * 315320765905721405000 ≤ (751576320960960644969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751576320960960644969 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082E0LogValue.lo = N3.frac (1918994051303) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G003082E0LogValue.hi = N3.frac (959497025811) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1918994051303 : Int) * (2199023255552 : Int) = (1918994051303 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.lo) = N3.frac (1918994051303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (959497025811 : Int) * (1099511627776 : Int) = (959497025811 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.hi) = N3.frac (959497025811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082E0AtanValue.lo = N3.frac (1627913720725) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G003082E0AtanValue.hi = N3.frac (1627913720727) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1918994051303 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-280029204249 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.lo) - (1 : Rat)) = N3.frac (-280029204249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751576320960960644969 : Int) * (-280029204249 : Int) * (693397697185149569926231490560000 : Int) = (-210463319091088828405274875273281 : Int) * 315320765905721405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.lo) - (1 : Rat))) = N3.frac (-210463319091088828405274875273281) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (1627913720725 : Int) * (2166867803703592406019473408 : Int) = (691759953826809344666015625 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082E0AtanValue.lo) = N3.frac (691759953826809344666015625) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-210463319091088828405274875273281 : Int) * 2166867803703592406019473408 + (691759953826809344666015625 : Int) * 693397697185149569926231490560000) * (693397697185149569926231490560000 : Int) = (10899866133490161887850124726719 : Int) * 693397697185149569926231490560000 * 2166867803703592406019473408 := rfl
  have hBridge57 : ((q11EdgeS003G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082E0AtanValue.lo)) = N3.frac (10899866133490161887850124726719) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((959497025811 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-140014601965 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.hi) - (1 : Rat)) = N3.frac (-140014601965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751576320960960644969 : Int) * (-140014601965 : Int) * (69339769718514956992623149056000 : Int) = (-21046331885133598201872842952817 : Int) * 315320765905721405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.hi) - (1 : Rat))) = N3.frac (-21046331885133598201872842952817) (69339769718514956992623149056000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (1627913720727 : Int) * (2166867803703592406019473408 : Int) = (691759953827659217659921875 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082E0AtanValue.hi) = N3.frac (691759953827659217659921875) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-21046331885133598201872842952817 : Int) * 2166867803703592406019473408 + (691759953827659217659921875 : Int) * 69339769718514956992623149056000) * (69339769718514956992623149056000 : Int) = (1089986637351496763244657047183 : Int) * 69339769718514956992623149056000 * 2166867803703592406019473408 := rfl
  have hBridge77 : ((q11EdgeS003G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082E0AtanValue.hi)) = N3.frac (1089986637351496763244657047183) (69339769718514956992623149056000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (693397697185149569926231490560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (17283774670 : Int) * 693397697185149569926231490560000 ≤ (10899866133490161887850124726719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129244768539454190302162734546944 rfl
  have hInt80 : (10899866133490161887850124726719 : Int) * 1099511627776 < ((17283774670 : Int)+1) * 693397697185149569926231490560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564152928645695379624068756013055 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082E0AtanValue.lo))) = N3.frac (17283774670) 1099511627776 := root129_rdn_cert (17283774670 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69339769718514956992623149056000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((17283775051 : Int)-1) * 69339769718514956992623149056000 < (1089986637351496763244657047183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54818470904205139576526112555007 rfl
  have hInt84 : (1089986637351496763244657047183 : Int) * 1099511627776 ≤ (17283775051 : Int) * 69339769718514956992623149056000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14521298814309817416097036500992 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082E0AtanValue.hi))) = N3.frac (17283775051) 1099511627776 := root129_rup_cert (17283775051 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082E0.g.lo = N3.frac (8641887335) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (17283774670 : Int) * 549755813888 = (8641887335 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082E0AtanValue.lo))) = q11EdgeS003G003082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082E0.g.hi = N3.frac (17283775051) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (17283775051 : Int) * 1099511627776 = (17283775051 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082E0AtanValue.hi))) = q11EdgeS003G003082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082E0.l.lo = N3.frac (1918994051303) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1918994051303 : Int) * 2199023255552 = (1918994051303 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.lo) = q11EdgeS003G003082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082E0.l.hi = N3.frac (959497025811) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (959497025811 : Int) * 1099511627776 = (959497025811 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E0LogValue.hi) = q11EdgeS003G003082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082E0.a.lo = N3.frac (1627913720725) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1627913720725 : Int) * 1099511627776 = (1627913720725 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G003082E0AtanValue.lo = q11EdgeS003G003082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082E0.a.hi = N3.frac (1627913720727) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1627913720727 : Int) * 1099511627776 = (1627913720727 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G003082E0AtanValue.hi = q11EdgeS003G003082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082E0_exact : edge (q11EdgeS003G003082X) q11EdgeS003G003082Y = q11EdgeS003G003082E0 := by
  rw [q11EdgeS003G003082E0U_exact]
  exact q11EdgeS003G003082E0AtU_exact

end Li2Lean.P0.Q11Data
end
