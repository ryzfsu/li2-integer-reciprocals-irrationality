/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G016.Coordinates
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
def q11EdgeS000G016082F03U : Rat := ((29534682767160830536461 : Rat) / 5000800873831521445000)
def q11EdgeS000G016082F03LogArgument : Rat := ((872318485469126342084892490196632333050404521 : Rat) / 25008009379714108465839870883494888025000000)
def q11EdgeS000G016082F03AtanArgument : Rat := ((29534682767160830536461 : Rat) / 144911394650000000000)
theorem q11EdgeS000G016082F03U_exact : q11EdgeS000G016082X + frequencyEdge 3 = q11EdgeS000G016082F03U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 2 + (7 : Int) * 5000800873831521445000) * (5000800873831521445000 : Int) = (29534682767160830536461 : Int) * 5000800873831521445000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G016082X + frequencyEdge 3) = N3.frac (29534682767160830536461) (5000800873831521445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082F03U = N3.frac (29534682767160830536461) (5000800873831521445000) := rfl
  have hInt9 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29534682767160830536461 : Int) * 5000800873831521445000 = (29534682767160830536461 : Int) * 5000800873831521445000 := rfl
  have hBridge12 : (q11EdgeS000G016082X + frequencyEdge 3) = q11EdgeS000G016082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082F03LogArgument_exact : q11EdgeS000G016082F03U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082F03LogArgument := by
  have hBridge1 : q11EdgeS000G016082F03U = N3.frac (29534682767160830536461) (5000800873831521445000) := rfl
  have hInt2 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29534682767160830536461 : Int) * (29534682767160830536461 : Int) * (25008009379714108465839870883494888025000000 : Int) = (872297486156826934036269990196632333050404521 : Int) * 5000800873831521445000 * 5000800873831521445000 := rfl
  have hBridge6 : (q11EdgeS000G016082F03U * q11EdgeS000G016082F03U) = N3.frac (872297486156826934036269990196632333050404521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03U ^ 2) = (q11EdgeS000G016082F03U * q11EdgeS000G016082F03U) := pow_two q11EdgeS000G016082F03U
  have hBridge8 : (q11EdgeS000G016082F03U ^ 2) = N3.frac (872297486156826934036269990196632333050404521) (25008009379714108465839870883494888025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt10 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28982278930000000 : Int) * (28982278930000000 : Int) * (1000320375188564338633594835339795521 : Int) = (839972491976321944900000000000000 : Int) * 1000160174766304289 * 1000160174766304289 := rfl
  have hBridge14 : (q11EdgeS000G016082Y * q11EdgeS000G016082Y) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G016082Y ^ 2) = (q11EdgeS000G016082Y * q11EdgeS000G016082Y) := pow_two q11EdgeS000G016082Y
  have hBridge16 : (q11EdgeS000G016082Y ^ 2) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := hBridge15.trans hBridge14
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((872297486156826934036269990196632333050404521 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 25008009379714108465839870883494888025000000) * (25008009379714108465839870883494888025000000 : Int) = (872318485469126342084892490196632333050404521 : Int) * 25008009379714108465839870883494888025000000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082F03U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (872318485469126342084892490196632333050404521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082F03LogArgument = N3.frac (872318485469126342084892490196632333050404521) (25008009379714108465839870883494888025000000) := rfl
  have hInt23 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872318485469126342084892490196632333050404521 : Int) * 25008009379714108465839870883494888025000000 = (872318485469126342084892490196632333050404521 : Int) * 25008009379714108465839870883494888025000000 := rfl
  have hBridge26 : ((q11EdgeS000G016082F03U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082F03AtanArgument_exact : q11EdgeS000G016082F03U / q11EdgeS000G016082Y = q11EdgeS000G016082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G016082F03U = N3.frac (29534682767160830536461) (5000800873831521445000) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29534682767160830536461 : Int) * 1000160174766304289 * (144911394650000000000 : Int) = (29534682767160830536461 : Int) * 5000800873831521445000 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082F03U / q11EdgeS000G016082Y) = N3.frac (29534682767160830536461) (144911394650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082F03AtanArgument = N3.frac (29534682767160830536461) (144911394650000000000) := rfl
  have hInt10 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29534682767160830536461 : Int) * 144911394650000000000 = (29534682767160830536461 : Int) * 144911394650000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082F03U / q11EdgeS000G016082Y) = q11EdgeS000G016082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082F03LogK : Int := 5
def q11EdgeS000G016082F03LogDown : Rat := ((1198521420845 : Rat) / 1099511627776)
def q11EdgeS000G016082F03LogUp : Rat := ((599260710423 : Rat) / 549755813888)
def q11EdgeS000G016082F03LogY : Rat := ((99009793069 : Rat) / 2298033048621)
theorem q11EdgeS000G016082F03LogK_exact : logRed q11EdgeS000G016082F03LogArgument = q11EdgeS000G016082F03LogK := by
  have hBridge1 : q11EdgeS000G016082F03LogArgument = N3.frac (872318485469126342084892490196632333050404521) (25008009379714108465839870883494888025000000) := rfl
  have hInt2 : (25008009379714108465839870883494888025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4635568813616245284507015067826527964422119 : Int) * 872318485469126342084892490196632333050404521 + (161695891319593922250076166954337979882144198 : Int) * 25008009379714108465839870883494888025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082F03LogArgument.num = (872318485469126342084892490196632333050404521 : Int) ∧ q11EdgeS000G016082F03LogArgument.den = (25008009379714108465839870883494888025000000 : Nat) := N3.canonical hInt2 (-4635568813616245284507015067826527964422119) (161695891319593922250076166954337979882144198) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872318485469126342084892490196632333050404521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872318485469126342084892490196632333050404521 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872318485469126342084892490196632333050404521 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25008009379714108465839870883494888025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25008009379714108465839870883494888025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25008009379714108465839870883494888025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800256300150851470906875868271836416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872318485469126342084892490196632333050404521 : Int) * 1 * (800256300150851470906875868271836416800000000 : Int) = (872318485469126342084892490196632333050404521 : Int) * 25008009379714108465839870883494888025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082F03LogArgument / pow2z (5 : Int)) = N3.frac (872318485469126342084892490196632333050404521) (800256300150851470906875868271836416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800256300150851470906875868271836416800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800256300150851470906875868271836416799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872318485469126342084892490196632333050404521 : Int) * 3 ≤ (4 : Int) * 800256300150851470906875868271836416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584069744196026857372826002497448668048786437 rfl
  have hBridge42 : (q11EdgeS000G016082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800256300150851470906875868271836416800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800256300150851470906875868271836416799999999 rfl
  have hInt45 : (2 : Int) * 800256300150851470906875868271836416800000000 ≤ (872318485469126342084892490196632333050404521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016442856105676084440925734046224165551213563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G016082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G016082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872318485469126342084892490196632333050404521 : Int) - (Nat.log2 25008009379714108465839870883494888025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G016082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G016082F03LogDown_exact : rdn (q11EdgeS000G016082F03LogArgument / pow2z q11EdgeS000G016082F03LogK) = q11EdgeS000G016082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G016082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G016082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F03LogArgument = N3.frac (872318485469126342084892490196632333050404521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800256300150851470906875868271836416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872318485469126342084892490196632333050404521 : Int) * 1 * (800256300150851470906875868271836416800000000 : Int) = (872318485469126342084892490196632333050404521 : Int) * 25008009379714108465839870883494888025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F03LogArgument / pow2z q11EdgeS000G016082F03LogK) = N3.frac (872318485469126342084892490196632333050404521) (800256300150851470906875868271836416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800256300150851470906875868271836416800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198521420845 : Int) * 800256300150851470906875868271836416800000000 ≤ (872318485469126342084892490196632333050404521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292814630493709152852901865093210143979575296 rfl
  have hInt18 : (872318485469126342084892490196632333050404521 : Int) * 1099511627776 < ((1198521420845 : Int)+1) * 800256300150851470906875868271836416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507441669657142318053974003178626272820424703 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082F03LogArgument / pow2z q11EdgeS000G016082F03LogK)) = N3.frac (1198521420845) 1099511627776 := root129_rdn_cert (1198521420845 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082F03LogDown = N3.frac (1198521420845) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198521420845 : Int) * 1099511627776 = (1198521420845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082F03LogArgument / pow2z q11EdgeS000G016082F03LogK)) = q11EdgeS000G016082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082F03LogUp_exact : rup (q11EdgeS000G016082F03LogArgument / pow2z q11EdgeS000G016082F03LogK) = q11EdgeS000G016082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G016082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G016082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F03LogArgument = N3.frac (872318485469126342084892490196632333050404521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800256300150851470906875868271836416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872318485469126342084892490196632333050404521 : Int) * 1 * (800256300150851470906875868271836416800000000 : Int) = (872318485469126342084892490196632333050404521 : Int) * 25008009379714108465839870883494888025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F03LogArgument / pow2z q11EdgeS000G016082F03LogK) = N3.frac (872318485469126342084892490196632333050404521) (800256300150851470906875868271836416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800256300150851470906875868271836416800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198521420846 : Int)-1) * 800256300150851470906875868271836416800000000 < (872318485469126342084892490196632333050404521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292814630493709152852901865093210143979575295 rfl
  have hInt18 : (872318485469126342084892490196632333050404521 : Int) * 1099511627776 ≤ (1198521420846 : Int) * 800256300150851470906875868271836416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507441669657142318053974003178626272820424704 rfl
  have hBridge19 : (rup (q11EdgeS000G016082F03LogArgument / pow2z q11EdgeS000G016082F03LogK)) = N3.frac (1198521420846) 1099511627776 := root129_rup_cert (1198521420846 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082F03LogUp = N3.frac (599260710423) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198521420846 : Int) * 549755813888 = (599260710423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082F03LogArgument / pow2z q11EdgeS000G016082F03LogK)) = q11EdgeS000G016082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082F03LogY_exact : logCoordinate q11EdgeS000G016082F03LogDown = q11EdgeS000G016082F03LogY := by
  have hBridge1 : q11EdgeS000G016082F03LogDown = N3.frac (1198521420845) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1198521420845 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (99009793069 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082F03LogDown - (1 : Rat)) = N3.frac (99009793069) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1198521420845 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2298033048621 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082F03LogDown + (1 : Rat)) = N3.frac (2298033048621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99009793069 : Int) * 1099511627776 * (2298033048621 : Int) = (99009793069 : Int) * 1099511627776 * (2298033048621 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082F03LogDown - (1 : Rat)) / (q11EdgeS000G016082F03LogDown + (1 : Rat))) = N3.frac (99009793069) (2298033048621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082F03LogDown = ((q11EdgeS000G016082F03LogDown - (1 : Rat)) / (q11EdgeS000G016082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082F03LogDown = N3.frac (99009793069) (2298033048621) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt23 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99009793069 : Int) * 2298033048621 = (99009793069 : Int) * 2298033048621 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082F03LogDown = q11EdgeS000G016082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082F03LogH0 : Rat := ((47948876024114768446401041279345478791318583044785852665898291497752209238000393554449636160042788384668975051776859464274924 : Rat) / 47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345)
def q11EdgeS000G016082F03LogH1 : Rat := ((3028027198044488724738280817227817807219398333142669696520756403048199586734135487823370886660236939 : Rat) / 9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545)
def q11EdgeS000G016082F03LogH2 : Rat := ((344104770611585924239344710784070654068788715304646844369452258232173151584 : Rat) / 1718242315292129919425686788804479678125522957663433220437923100888805206745)
def q11EdgeS000G016082F03LogH3 : Rat := ((9309606994559010001561836551288107962089244995527 : Rat) / 65073155324576635213793907719127233538846306283389)
def q11EdgeS000G016082F03LogH4 : Rat := ((195888017744813793447700 : Rat) / 1760318630851442450000547)
def q11EdgeS000G016082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082F03LogP1 : Rat := ((9802939123566200438761 : Rat) / 5280955892554327350001641)
def q11EdgeS000G016082F03LogP2 : Rat := ((96097615460344865994500528030059148911215121 : Rat) / 27888495139104272234483103308197385802362702692881)
def q11EdgeS000G016082F03LogP3 : Rat := ((942039074277634853967214649192484898449499232230391119943857705081 : Rat) / 147277912739325421665058867611812543839330539228294276037536265790469017721)
def q11EdgeS000G016082F03LogP4 : Rat := ((9234751697164312611049603367353313664479129707235736653179008345434381194266812739044641 : Rat) / 777768161123842620730040262275479324882030150198163698119233308460785006228671304994547129008080161)
def q11EdgeS000G016082F03LogP5 : Rat := ((90527708708551408717043762143347590448543425284188079001937886801291198049233429183423897452937942930165729801 : Rat) / 4107359353528100193296456483779660377581028746822676446514855927959745800127971620723939695520795365925911868073405609544201)
def q11EdgeS000G016082F03LogP6 : Rat := ((887437617465863237559881341106443246820208989572092133127580814786865774748531890258439382317908644727369023175634518718771973216561 : Rat) / 21690783580852353329300945878121452000206575074048962957611896900967679956234513759107228752762346870620197665301318689586464663771572106802612033841)
theorem q11EdgeS000G016082F03LogH6_exact : hsum (q11EdgeS000G016082F03LogY ^ 2) 6 0 = q11EdgeS000G016082F03LogH6 := by
  have hBridge1 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt2 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge6 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge8 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082F03LogH5_exact : hsum (q11EdgeS000G016082F03LogY ^ 2) 5 1 = q11EdgeS000G016082F03LogH5 := by
  have hBridge1 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt2 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge6 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge8 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9802939123566200438761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5280955892554327350001641 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH6)) = q11EdgeS000G016082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F03LogY ^ 2) 5 0 q11EdgeS000G016082F03LogH6 q11EdgeS000G016082F03LogH5 q11EdgeS000G016082F03LogH6_exact hBridge32
theorem q11EdgeS000G016082F03LogH4_exact : hsum (q11EdgeS000G016082F03LogY ^ 2) 4 2 = q11EdgeS000G016082F03LogH4 := by
  have hBridge1 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt2 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge6 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge8 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F03LogH4 = N3.frac (195888017744813793447700) (1760318630851442450000547) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9802939123566200438761 : Int) * (1 : Int) * (5280955892554327350001641 : Int) = (891176283960563676251 : Int) * 5280955892554327350001641 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH5) = N3.frac (891176283960563676251) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1760318630851442450000547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5280955892554327350001641 + (891176283960563676251 : Int) * 9) * (1760318630851442450000547 : Int) = (195888017744813793447700 : Int) * 9 * 5280955892554327350001641 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH5)) = N3.frac (195888017744813793447700) (1760318630851442450000547) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1760318630851442450000547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1760318630851442450000547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195888017744813793447700 : Int) * 1760318630851442450000547 = (195888017744813793447700 : Int) * 1760318630851442450000547 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH5)) = q11EdgeS000G016082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F03LogY ^ 2) 4 1 q11EdgeS000G016082F03LogH5 q11EdgeS000G016082F03LogH4 q11EdgeS000G016082F03LogH5_exact hBridge32
theorem q11EdgeS000G016082F03LogH3_exact : hsum (q11EdgeS000G016082F03LogY ^ 2) 3 3 = q11EdgeS000G016082F03LogH3 := by
  have hBridge1 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt2 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge6 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge8 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F03LogH3 = N3.frac (9309606994559010001561836551288107962089244995527) (65073155324576635213793907719127233538846306283389) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F03LogH4 = N3.frac (195888017744813793447700) (1760318630851442450000547) := rfl
  have hInt19 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1760318630851442450000547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9296165046368090744827701102732461934120900897627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9802939123566200438761 : Int) * (195888017744813793447700 : Int) * (9296165046368090744827701102732461934120900897627 : Int) = (1920278312988465247733635507949432566906299700 : Int) * 5280955892554327350001641 * 1760318630851442450000547 := rfl
  have hBridge23 : ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH4) = N3.frac (1920278312988465247733635507949432566906299700) (9296165046368090744827701102732461934120900897627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9296165046368090744827701102732461934120900897627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65073155324576635213793907719127233538846306283389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9296165046368090744827701102732461934120900897627 + (1920278312988465247733635507949432566906299700 : Int) * 7) * (65073155324576635213793907719127233538846306283389 : Int) = (9309606994559010001561836551288107962089244995527 : Int) * 7 * 9296165046368090744827701102732461934120900897627 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH4)) = N3.frac (9309606994559010001561836551288107962089244995527) (65073155324576635213793907719127233538846306283389) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65073155324576635213793907719127233538846306283389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65073155324576635213793907719127233538846306283389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9309606994559010001561836551288107962089244995527 : Int) * 65073155324576635213793907719127233538846306283389 = (9309606994559010001561836551288107962089244995527 : Int) * 65073155324576635213793907719127233538846306283389 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH4)) = q11EdgeS000G016082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F03LogY ^ 2) 3 2 q11EdgeS000G016082F03LogH4 q11EdgeS000G016082F03LogH3 q11EdgeS000G016082F03LogH4_exact hBridge32
theorem q11EdgeS000G016082F03LogH2_exact : hsum (q11EdgeS000G016082F03LogY ^ 2) 2 4 = q11EdgeS000G016082F03LogH2 := by
  have hBridge1 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt2 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge6 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge8 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F03LogH2 = N3.frac (344104770611585924239344710784070654068788715304646844369452258232173151584) (1718242315292129919425686788804479678125522957663433220437923100888805206745) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F03LogH3 = N3.frac (9309606994559010001561836551288107962089244995527) (65073155324576635213793907719127233538846306283389) := rfl
  have hInt19 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65073155324576635213793907719127233538846306283389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (343648463058425983885137357760895935625104591532686644087584620177761041349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9802939123566200438761 : Int) * (9309606994559010001561836551288107962089244995527 : Int) * (343648463058425983885137357760895935625104591532686644087584620177761041349 : Int) = (91261510631988070841470604634943688736824754392040056373527610882422047 : Int) * 5280955892554327350001641 * 65073155324576635213793907719127233538846306283389 := rfl
  have hBridge23 : ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH3) = N3.frac (91261510631988070841470604634943688736824754392040056373527610882422047) (343648463058425983885137357760895935625104591532686644087584620177761041349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (343648463058425983885137357760895935625104591532686644087584620177761041349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1718242315292129919425686788804479678125522957663433220437923100888805206745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 343648463058425983885137357760895935625104591532686644087584620177761041349 + (91261510631988070841470604634943688736824754392040056373527610882422047 : Int) * 5) * (1718242315292129919425686788804479678125522957663433220437923100888805206745 : Int) = (344104770611585924239344710784070654068788715304646844369452258232173151584 : Int) * 5 * 343648463058425983885137357760895935625104591532686644087584620177761041349 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH3)) = N3.frac (344104770611585924239344710784070654068788715304646844369452258232173151584) (1718242315292129919425686788804479678125522957663433220437923100888805206745) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1718242315292129919425686788804479678125522957663433220437923100888805206745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1718242315292129919425686788804479678125522957663433220437923100888805206745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (344104770611585924239344710784070654068788715304646844369452258232173151584 : Int) * 1718242315292129919425686788804479678125522957663433220437923100888805206745 = (344104770611585924239344710784070654068788715304646844369452258232173151584 : Int) * 1718242315292129919425686788804479678125522957663433220437923100888805206745 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH3)) = q11EdgeS000G016082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F03LogY ^ 2) 2 3 q11EdgeS000G016082F03LogH3 q11EdgeS000G016082F03LogH2 q11EdgeS000G016082F03LogH3_exact hBridge32
theorem q11EdgeS000G016082F03LogH1_exact : hsum (q11EdgeS000G016082F03LogY ^ 2) 1 5 = q11EdgeS000G016082F03LogH1 := by
  have hBridge1 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt2 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge6 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge8 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F03LogH1 = N3.frac (3028027198044488724738280817227817807219398333142669696520756403048199586734135487823370886660236939) (9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F03LogH2 = N3.frac (344104770611585924239344710784070654068788715304646844369452258232173151584) (1718242315292129919425686788804479678125522957663433220437923100888805206745) := rfl
  have hInt19 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1718242315292129919425686788804479678125522957663433220437923100888805206745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9802939123566200438761 : Int) * (344104770611585924239344710784070654068788715304646844369452258232173151584 : Int) * (9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545 : Int) = (3373238118434088565902019489842654900392193483144203834849092367369006955969301733465384962147424 : Int) * 5280955892554327350001641 * 1718242315292129919425686788804479678125522957663433220437923100888805206745 := rfl
  have hBridge23 : ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH2) = N3.frac (3373238118434088565902019489842654900392193483144203834849092367369006955969301733465384962147424) (9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545 + (3373238118434088565902019489842654900392193483144203834849092367369006955969301733465384962147424 : Int) * 3) * (9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545 : Int) = (3028027198044488724738280817227817807219398333142669696520756403048199586734135487823370886660236939 : Int) * 3 * 9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH2)) = N3.frac (3028027198044488724738280817227817807219398333142669696520756403048199586734135487823370886660236939) (9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3028027198044488724738280817227817807219398333142669696520756403048199586734135487823370886660236939 : Int) * 9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545 = (3028027198044488724738280817227817807219398333142669696520756403048199586734135487823370886660236939 : Int) * 9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH2)) = q11EdgeS000G016082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F03LogY ^ 2) 1 4 q11EdgeS000G016082F03LogH2 q11EdgeS000G016082F03LogH1 q11EdgeS000G016082F03LogH2_exact hBridge32
theorem q11EdgeS000G016082F03LogH0_exact : hsum (q11EdgeS000G016082F03LogY ^ 2) 0 6 = q11EdgeS000G016082F03LogH0 := by
  have hBridge1 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt2 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge6 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge8 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F03LogH0 = N3.frac (47948876024114768446401041279345478791318583044785852665898291497752209238000393554449636160042788384668975051776859464274924) (47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F03LogH1 = N3.frac (3028027198044488724738280817227817807219398333142669696520756403048199586734135487823370886660236939) (9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545) := rfl
  have hInt19 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9802939123566200438761 : Int) * (3028027198044488724738280817227817807219398333142669696520756403048199586734135487823370886660236939 : Int) * (47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345 : Int) = (29683566286932857942382301916107719539914331854627456558305671555174903174057979337006378966842448866669924253794019592579 : Int) * 5280955892554327350001641 * 9073961879778163908517136393213925456957018418978576478057721932042491739334498558269716505094268545 := rfl
  have hBridge23 : ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH1) = N3.frac (29683566286932857942382301916107719539914331854627456558305671555174903174057979337006378966842448866669924253794019592579) (47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345 + (29683566286932857942382301916107719539914331854627456558305671555174903174057979337006378966842448866669924253794019592579 : Int) * 1) * (47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345 : Int) = (47948876024114768446401041279345478791318583044785852665898291497752209238000393554449636160042788384668975051776859464274924 : Int) * 1 * 47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH1)) = N3.frac (47948876024114768446401041279345478791318583044785852665898291497752209238000393554449636160042788384668975051776859464274924) (47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47948876024114768446401041279345478791318583044785852665898291497752209238000393554449636160042788384668975051776859464274924 : Int) * 47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345 = (47948876024114768446401041279345478791318583044785852665898291497752209238000393554449636160042788384668975051776859464274924 : Int) * 47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082F03LogY ^ 2) * q11EdgeS000G016082F03LogH1)) = q11EdgeS000G016082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F03LogY ^ 2) 0 5 q11EdgeS000G016082F03LogH1 q11EdgeS000G016082F03LogH0 q11EdgeS000G016082F03LogH1_exact hBridge32
theorem q11EdgeS000G016082F03LogP0_exact : (q11EdgeS000G016082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082F03LogP0 := by
  have hBridge1 : q11EdgeS000G016082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082F03LogP1_exact : (q11EdgeS000G016082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082F03LogP1 := by
  have hBridge1 : q11EdgeS000G016082F03LogP1 = N3.frac (9802939123566200438761) (5280955892554327350001641) := rfl
  have hBridge2 : q11EdgeS000G016082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt4 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge8 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge10 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9802939123566200438761 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 1 * 5280955892554327350001641 := rfl
  have hBridge15 : (q11EdgeS000G016082F03LogP0 * (q11EdgeS000G016082F03LogY ^ 2)) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9802939123566200438761 : Int) * 5280955892554327350001641 = (9802939123566200438761 : Int) * 5280955892554327350001641 := rfl
  have hBridge19 : (q11EdgeS000G016082F03LogP0 * (q11EdgeS000G016082F03LogY ^ 2)) = q11EdgeS000G016082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F03LogY ^ 2) 0 q11EdgeS000G016082F03LogP0 q11EdgeS000G016082F03LogP1 q11EdgeS000G016082F03LogP0_exact hBridge19
theorem q11EdgeS000G016082F03LogP2_exact : (q11EdgeS000G016082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082F03LogP2 := by
  have hBridge1 : q11EdgeS000G016082F03LogP2 = N3.frac (96097615460344865994500528030059148911215121) (27888495139104272234483103308197385802362702692881) := rfl
  have hBridge2 : q11EdgeS000G016082F03LogP1 = N3.frac (9802939123566200438761) (5280955892554327350001641) := rfl
  have hBridge3 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt4 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge8 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge10 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge9.trans hBridge8
  have hInt11 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27888495139104272234483103308197385802362702692881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9802939123566200438761 : Int) * (9802939123566200438761 : Int) * (27888495139104272234483103308197385802362702692881 : Int) = (96097615460344865994500528030059148911215121 : Int) * 5280955892554327350001641 * 5280955892554327350001641 := rfl
  have hBridge15 : (q11EdgeS000G016082F03LogP1 * (q11EdgeS000G016082F03LogY ^ 2)) = N3.frac (96097615460344865994500528030059148911215121) (27888495139104272234483103308197385802362702692881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27888495139104272234483103308197385802362702692881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27888495139104272234483103308197385802362702692881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96097615460344865994500528030059148911215121 : Int) * 27888495139104272234483103308197385802362702692881 = (96097615460344865994500528030059148911215121 : Int) * 27888495139104272234483103308197385802362702692881 := rfl
  have hBridge19 : (q11EdgeS000G016082F03LogP1 * (q11EdgeS000G016082F03LogY ^ 2)) = q11EdgeS000G016082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F03LogY ^ 2) 1 q11EdgeS000G016082F03LogP1 q11EdgeS000G016082F03LogP2 q11EdgeS000G016082F03LogP1_exact hBridge19
theorem q11EdgeS000G016082F03LogP3_exact : (q11EdgeS000G016082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082F03LogP3 := by
  have hBridge1 : q11EdgeS000G016082F03LogP3 = N3.frac (942039074277634853967214649192484898449499232230391119943857705081) (147277912739325421665058867611812543839330539228294276037536265790469017721) := rfl
  have hBridge2 : q11EdgeS000G016082F03LogP2 = N3.frac (96097615460344865994500528030059148911215121) (27888495139104272234483103308197385802362702692881) := rfl
  have hBridge3 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt4 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge8 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge10 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge9.trans hBridge8
  have hInt11 : (27888495139104272234483103308197385802362702692881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147277912739325421665058867611812543839330539228294276037536265790469017721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96097615460344865994500528030059148911215121 : Int) * (9802939123566200438761 : Int) * (147277912739325421665058867611812543839330539228294276037536265790469017721 : Int) = (942039074277634853967214649192484898449499232230391119943857705081 : Int) * 27888495139104272234483103308197385802362702692881 * 5280955892554327350001641 := rfl
  have hBridge15 : (q11EdgeS000G016082F03LogP2 * (q11EdgeS000G016082F03LogY ^ 2)) = N3.frac (942039074277634853967214649192484898449499232230391119943857705081) (147277912739325421665058867611812543839330539228294276037536265790469017721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147277912739325421665058867611812543839330539228294276037536265790469017721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147277912739325421665058867611812543839330539228294276037536265790469017721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (942039074277634853967214649192484898449499232230391119943857705081 : Int) * 147277912739325421665058867611812543839330539228294276037536265790469017721 = (942039074277634853967214649192484898449499232230391119943857705081 : Int) * 147277912739325421665058867611812543839330539228294276037536265790469017721 := rfl
  have hBridge19 : (q11EdgeS000G016082F03LogP2 * (q11EdgeS000G016082F03LogY ^ 2)) = q11EdgeS000G016082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F03LogY ^ 2) 2 q11EdgeS000G016082F03LogP2 q11EdgeS000G016082F03LogP3 q11EdgeS000G016082F03LogP2_exact hBridge19
theorem q11EdgeS000G016082F03LogP4_exact : (q11EdgeS000G016082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082F03LogP4 := by
  have hBridge1 : q11EdgeS000G016082F03LogP4 = N3.frac (9234751697164312611049603367353313664479129707235736653179008345434381194266812739044641) (777768161123842620730040262275479324882030150198163698119233308460785006228671304994547129008080161) := rfl
  have hBridge2 : q11EdgeS000G016082F03LogP3 = N3.frac (942039074277634853967214649192484898449499232230391119943857705081) (147277912739325421665058867611812543839330539228294276037536265790469017721) := rfl
  have hBridge3 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt4 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge8 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge10 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge9.trans hBridge8
  have hInt11 : (147277912739325421665058867611812543839330539228294276037536265790469017721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (777768161123842620730040262275479324882030150198163698119233308460785006228671304994547129008080161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (942039074277634853967214649192484898449499232230391119943857705081 : Int) * (9802939123566200438761 : Int) * (777768161123842620730040262275479324882030150198163698119233308460785006228671304994547129008080161 : Int) = (9234751697164312611049603367353313664479129707235736653179008345434381194266812739044641 : Int) * 147277912739325421665058867611812543839330539228294276037536265790469017721 * 5280955892554327350001641 := rfl
  have hBridge15 : (q11EdgeS000G016082F03LogP3 * (q11EdgeS000G016082F03LogY ^ 2)) = N3.frac (9234751697164312611049603367353313664479129707235736653179008345434381194266812739044641) (777768161123842620730040262275479324882030150198163698119233308460785006228671304994547129008080161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777768161123842620730040262275479324882030150198163698119233308460785006228671304994547129008080161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (777768161123842620730040262275479324882030150198163698119233308460785006228671304994547129008080161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9234751697164312611049603367353313664479129707235736653179008345434381194266812739044641 : Int) * 777768161123842620730040262275479324882030150198163698119233308460785006228671304994547129008080161 = (9234751697164312611049603367353313664479129707235736653179008345434381194266812739044641 : Int) * 777768161123842620730040262275479324882030150198163698119233308460785006228671304994547129008080161 := rfl
  have hBridge19 : (q11EdgeS000G016082F03LogP3 * (q11EdgeS000G016082F03LogY ^ 2)) = q11EdgeS000G016082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F03LogY ^ 2) 3 q11EdgeS000G016082F03LogP3 q11EdgeS000G016082F03LogP4 q11EdgeS000G016082F03LogP3_exact hBridge19
theorem q11EdgeS000G016082F03LogP5_exact : (q11EdgeS000G016082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082F03LogP5 := by
  have hBridge1 : q11EdgeS000G016082F03LogP5 = N3.frac (90527708708551408717043762143347590448543425284188079001937886801291198049233429183423897452937942930165729801) (4107359353528100193296456483779660377581028746822676446514855927959745800127971620723939695520795365925911868073405609544201) := rfl
  have hBridge2 : q11EdgeS000G016082F03LogP4 = N3.frac (9234751697164312611049603367353313664479129707235736653179008345434381194266812739044641) (777768161123842620730040262275479324882030150198163698119233308460785006228671304994547129008080161) := rfl
  have hBridge3 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt4 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge8 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge10 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge9.trans hBridge8
  have hInt11 : (777768161123842620730040262275479324882030150198163698119233308460785006228671304994547129008080161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4107359353528100193296456483779660377581028746822676446514855927959745800127971620723939695520795365925911868073405609544201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9234751697164312611049603367353313664479129707235736653179008345434381194266812739044641 : Int) * (9802939123566200438761 : Int) * (4107359353528100193296456483779660377581028746822676446514855927959745800127971620723939695520795365925911868073405609544201 : Int) = (90527708708551408717043762143347590448543425284188079001937886801291198049233429183423897452937942930165729801 : Int) * 777768161123842620730040262275479324882030150198163698119233308460785006228671304994547129008080161 * 5280955892554327350001641 := rfl
  have hBridge15 : (q11EdgeS000G016082F03LogP4 * (q11EdgeS000G016082F03LogY ^ 2)) = N3.frac (90527708708551408717043762143347590448543425284188079001937886801291198049233429183423897452937942930165729801) (4107359353528100193296456483779660377581028746822676446514855927959745800127971620723939695520795365925911868073405609544201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4107359353528100193296456483779660377581028746822676446514855927959745800127971620723939695520795365925911868073405609544201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4107359353528100193296456483779660377581028746822676446514855927959745800127971620723939695520795365925911868073405609544201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90527708708551408717043762143347590448543425284188079001937886801291198049233429183423897452937942930165729801 : Int) * 4107359353528100193296456483779660377581028746822676446514855927959745800127971620723939695520795365925911868073405609544201 = (90527708708551408717043762143347590448543425284188079001937886801291198049233429183423897452937942930165729801 : Int) * 4107359353528100193296456483779660377581028746822676446514855927959745800127971620723939695520795365925911868073405609544201 := rfl
  have hBridge19 : (q11EdgeS000G016082F03LogP4 * (q11EdgeS000G016082F03LogY ^ 2)) = q11EdgeS000G016082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F03LogY ^ 2) 4 q11EdgeS000G016082F03LogP4 q11EdgeS000G016082F03LogP5 q11EdgeS000G016082F03LogP4_exact hBridge19
theorem q11EdgeS000G016082F03LogP6_exact : (q11EdgeS000G016082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082F03LogP6 := by
  have hBridge1 : q11EdgeS000G016082F03LogP6 = N3.frac (887437617465863237559881341106443246820208989572092133127580814786865774748531890258439382317908644727369023175634518718771973216561) (21690783580852353329300945878121452000206575074048962957611896900967679956234513759107228752762346870620197665301318689586464663771572106802612033841) := rfl
  have hBridge2 : q11EdgeS000G016082F03LogP5 = N3.frac (90527708708551408717043762143347590448543425284188079001937886801291198049233429183423897452937942930165729801) (4107359353528100193296456483779660377581028746822676446514855927959745800127971620723939695520795365925911868073405609544201) := rfl
  have hBridge3 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hInt4 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge8 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge10 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge9.trans hBridge8
  have hInt11 : (4107359353528100193296456483779660377581028746822676446514855927959745800127971620723939695520795365925911868073405609544201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21690783580852353329300945878121452000206575074048962957611896900967679956234513759107228752762346870620197665301318689586464663771572106802612033841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90527708708551408717043762143347590448543425284188079001937886801291198049233429183423897452937942930165729801 : Int) * (9802939123566200438761 : Int) * (21690783580852353329300945878121452000206575074048962957611896900967679956234513759107228752762346870620197665301318689586464663771572106802612033841 : Int) = (887437617465863237559881341106443246820208989572092133127580814786865774748531890258439382317908644727369023175634518718771973216561 : Int) * 4107359353528100193296456483779660377581028746822676446514855927959745800127971620723939695520795365925911868073405609544201 * 5280955892554327350001641 := rfl
  have hBridge15 : (q11EdgeS000G016082F03LogP5 * (q11EdgeS000G016082F03LogY ^ 2)) = N3.frac (887437617465863237559881341106443246820208989572092133127580814786865774748531890258439382317908644727369023175634518718771973216561) (21690783580852353329300945878121452000206575074048962957611896900967679956234513759107228752762346870620197665301318689586464663771572106802612033841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21690783580852353329300945878121452000206575074048962957611896900967679956234513759107228752762346870620197665301318689586464663771572106802612033841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21690783580852353329300945878121452000206575074048962957611896900967679956234513759107228752762346870620197665301318689586464663771572106802612033841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (887437617465863237559881341106443246820208989572092133127580814786865774748531890258439382317908644727369023175634518718771973216561 : Int) * 21690783580852353329300945878121452000206575074048962957611896900967679956234513759107228752762346870620197665301318689586464663771572106802612033841 = (887437617465863237559881341106443246820208989572092133127580814786865774748531890258439382317908644727369023175634518718771973216561 : Int) * 21690783580852353329300945878121452000206575074048962957611896900967679956234513759107228752762346870620197665301318689586464663771572106802612033841 := rfl
  have hBridge19 : (q11EdgeS000G016082F03LogP5 * (q11EdgeS000G016082F03LogY ^ 2)) = q11EdgeS000G016082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F03LogY ^ 2) 5 q11EdgeS000G016082F03LogP5 q11EdgeS000G016082F03LogP6 q11EdgeS000G016082F03LogP5_exact hBridge19
def q11EdgeS000G016082F03LogPositive : QI := ⟨((1952709805337 : Rat) / 549755813888), ((976354902669 : Rat) / 274877906944)⟩
theorem q11EdgeS000G016082F03LogPositive_exact : logPos q11EdgeS000G016082F03LogArgument q11EdgeS000G016082F03LogK = q11EdgeS000G016082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082F03LogArgument q11EdgeS000G016082F03LogK q11EdgeS000G016082F03LogDown q11EdgeS000G016082F03LogUp q11EdgeS000G016082F03LogY q11EdgeS000G016082F03LogH0 q11EdgeS000G016082F03LogP6 q11EdgeS000G016082F03LogPositive
    q11EdgeS000G016082F03LogDown_exact q11EdgeS000G016082F03LogUp_exact q11EdgeS000G016082F03LogY_exact q11EdgeS000G016082F03LogH0_exact q11EdgeS000G016082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F03LogDown = N3.frac (1198521420845) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082F03LogUp = N3.frac (599260710423) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G016082F03LogY = N3.frac (99009793069) (2298033048621) := rfl
  have hBridge7 : q11EdgeS000G016082F03LogH0 = N3.frac (47948876024114768446401041279345478791318583044785852665898291497752209238000393554449636160042788384668975051776859464274924) (47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345) := rfl
  have hBridge8 : q11EdgeS000G016082F03LogP6 = N3.frac (887437617465863237559881341106443246820208989572092133127580814786865774748531890258439382317908644727369023175634518718771973216561) (21690783580852353329300945878121452000206575074048962957611896900967679956234513759107228752762346870620197665301318689586464663771572106802612033841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1198521420845 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198521420844 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2298033048621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2298033048620 rfl
  have hInt15 : (0 : Int) * 2298033048621 ≤ (99009793069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99009793069 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G016082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99009793069 : Int) * (47948876024114768446401041279345478791318583044785852665898291497752209238000393554449636160042788384668975051776859464274924 : Int) * (110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245 : Int) = (4747408293038738677785017714854122878889181140918539231869311834193088315292009137166619860388176244151831991940750416320554423365701756 : Int) * 2298033048621 * 47919192457827835588458658977429371071778668712931225209339985826197034334826335575112629781075945935802305127523065444682345 := rfl
  have hBridge21 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogH0) = N3.frac (4747408293038738677785017714854122878889181140918539231869311834193088315292009137166619860388176244151831991940750416320554423365701756) (110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4747408293038738677785017714854122878889181140918539231869311834193088315292009137166619860388176244151831991940750416320554423365701756 : Int) * (110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245 : Int) = (9494816586077477355570035429708245757778362281837078463738623668386176630584018274333239720776352488303663983881500832641108846731403512 : Int) * 1 * 110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogH0)) = N3.frac (9494816586077477355570035429708245757778362281837078463738623668386176630584018274333239720776352488303663983881500832641108846731403512) (110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21690783580852353329300945878121452000206575074048962957611896900967679956234513759107228752762346870620197665301318689586464663771572106802612033841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49846137519284464563015711783078364244533834039185847167704368233069499694815035509460755693949283454190011897810015976801868157064475580549534344813534450383261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99009793069 : Int) * (887437617465863237559881341106443246820208989572092133127580814786865774748531890258439382317908644727369023175634518718771973216561 : Int) * (49846137519284464563015711783078364244533834039185847167704368233069499694815035509460755693949283454190011897810015976801868157064475580549534344813534450383261 : Int) = (87865014866941499322258240079143149370261384304866420958364576248621995696930507966035500174176312487303044905420238941119020073968514933815709 : Int) * 2298033048621 * 21690783580852353329300945878121452000206575074048962957611896900967679956234513759107228752762346870620197665301318689586464663771572106802612033841 := rfl
  have hBridge31 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogP6) = N3.frac (87865014866941499322258240079143149370261384304866420958364576248621995696930507966035500174176312487303044905420238941119020073968514933815709) (49846137519284464563015711783078364244533834039185847167704368233069499694815035509460755693949283454190011897810015976801868157064475580549534344813534450383261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2298033048621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (99009793069 : Int) * (99009793069 : Int) * (5280955892554327350001641 : Int) = (9802939123566200438761 : Int) * 2298033048621 * 2298033048621 := rfl
  have hBridge36 : (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) = N3.frac (9802939123566200438761) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G016082F03LogY ^ 2) = (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogY) := pow_two q11EdgeS000G016082F03LogY
  have hBridge38 : (q11EdgeS000G016082F03LogY ^ 2) = N3.frac (9802939123566200438761) (5280955892554327350001641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5280955892554327350001641 - (9802939123566200438761 : Int) * 1) * (5280955892554327350001641 : Int) = (5271152953430761149562880 : Int) * 1 * 5280955892554327350001641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G016082F03LogY ^ 2)) = N3.frac (5271152953430761149562880) (5280955892554327350001641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49846137519284464563015711783078364244533834039185847167704368233069499694815035509460755693949283454190011897810015976801868157064475580549534344813534450383261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5280955892554327350001641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49753609071482923315017865354041156885016395737677197419327275455102643926797299757859971771926115189787239610802436267899347011779974215287362624041452547604480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5271152953430761149562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (87865014866941499322258240079143149370261384304866420958364576248621995696930507966035500174176312487303044905420238941119020073968514933815709 : Int) * 5280955892554327350001641 * (49753609071482923315017865354041156885016395737677197419327275455102643926797299757859971771926115189787239610802436267899347011779974215287362624041452547604480 : Int) = (87865014866941499322258240079143149370261384304866420958364576248621995696930507966035500174176312487303044905420238941119020073968514933815709 : Int) * 49846137519284464563015711783078364244533834039185847167704368233069499694815035509460755693949283454190011897810015976801868157064475580549534344813534450383261 * (5271152953430761149562880 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogP6) / ((1 : Rat) - (q11EdgeS000G016082F03LogY ^ 2))) = N3.frac (87865014866941499322258240079143149370261384304866420958364576248621995696930507966035500174176312487303044905420238941119020073968514933815709) (49753609071482923315017865354041156885016395737677197419327275455102643926797299757859971771926115189787239610802436267899347011779974215287362624041452547604480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49753609071482923315017865354041156885016395737677197419327275455102643926797299757859971771926115189787239610802436267899347011779974215287362624041452547604480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (87865014866941499322258240079143149370261384304866420958364576248621995696930507966035500174176312487303044905420238941119020073968514933815709 : Int) * (24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240 : Int) = (87865014866941499322258240079143149370261384304866420958364576248621995696930507966035500174176312487303044905420238941119020073968514933815709 : Int) * 1 * 49753609071482923315017865354041156885016395737677197419327275455102643926797299757859971771926115189787239610802436267899347011779974215287362624041452547604480 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogP6) / ((1 : Rat) - (q11EdgeS000G016082F03LogY ^ 2)))) = N3.frac (87865014866941499322258240079143149370261384304866420958364576248621995696930507966035500174176312487303044905420238941119020073968514933815709) (24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G016082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G016082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G016082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G016082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((599260710423 : Int) * 1099511627776 - (1198521420845 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G016082F03LogUp - q11EdgeS000G016082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198521420845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1198521420845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1198521420845 : Int) = (1 : Int) * 1099511627776 * (1198521420845 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G016082F03LogUp - q11EdgeS000G016082F03LogDown) / q11EdgeS000G016082F03LogDown) = N3.frac (1) (1198521420845) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (710765843878327475928826647914873669785948510538245677418961077930037770382818567969428168170373074139817708725749089541419243025428203075533751772020750680064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((9494816586077477355570035429708245757778362281837078463738623668386176630584018274333239720776352488303663983881500832641108846731403512 : Int) * 24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240 - (87865014866941499322258240079143149370261384304866420958364576248621995696930507966035500174176312487303044905420238941119020073968514933815709 : Int) * 110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245) * (710765843878327475928826647914873669785948510538245677418961077930037770382818567969428168170373074139817708725749089541419243025428203075533751772020750680064 : Int) = (61284037334676330008482502367752301837688934001802052447669716857873458475409281410301533575380280515591641284690671174938984965629281633631037749707648050369 : Int) * 110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245 * 24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogP6) / ((1 : Rat) - (q11EdgeS000G016082F03LogY ^ 2))))) = N3.frac (61284037334676330008482502367752301837688934001802052447669716857873458475409281410301533575380280515591641284690671174938984965629281633631037749707648050369) (710765843878327475928826647914873669785948510538245677418961077930037770382818567969428168170373074139817708725749089541419243025428203075533751772020750680064) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G016082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (710765843878327475928826647914873669785948510538245677418961077930037770382818567969428168170373074139817708725749089541419243025428203075533751772020750680064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (67783913028557536690600075522887579897494174054932182065864665787700440443307740017836396042859370626432200310301693872587131788771457965424895455553126400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((61284037334676330008482502367752301837688934001802052447669716857873458475409281410301533575380280515591641284690671174938984965629281633631037749707648050369 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 710765843878327475928826647914873669785948510538245677418961077930037770382818567969428168170373074139817708725749089541419243025428203075533751772020750680064) * (67783913028557536690600075522887579897494174054932182065864665787700440443307740017836396042859370626432200310301693872587131788771457965424895455553126400000000000000000000 : Int) = (240765642256502256122477419850357762085136439995720342079088570653564233900849779289823488844466310984506111405276402030279919258266506316276106336396109344412934828955197169 : Int) * 710765843878327475928826647914873669785948510538245677418961077930037770382818567969428168170373074139817708725749089541419243025428203075533751772020750680064 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogP6) / ((1 : Rat) - (q11EdgeS000G016082F03LogY ^ 2))))) + ((q11EdgeS000G016082F03LogK : Rat) * L2.lo)) = N3.frac (240765642256502256122477419850357762085136439995720342079088570653564233900849779289823488844466310984506111405276402030279919258266506316276106336396109344412934828955197169) (67783913028557536690600075522887579897494174054932182065864665787700440443307740017836396042859370626432200310301693872587131788771457965424895455553126400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((9494816586077477355570035429708245757778362281837078463738623668386176630584018274333239720776352488303663983881500832641108846731403512 : Int) * 24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240 + (87865014866941499322258240079143149370261384304866420958364576248621995696930507966035500174176312487303044905420238941119020073968514933815709 : Int) * 110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245) * (24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240 : Int) = (2144941306713671726026917316754329208835592848349370576191208699758412963368477346604545068999325750116707793316798465728954284637502739415126469176797549394333 : Int) * 110119887931318530992899611612327408033786200279334133752924296551452500259089974814274063951246471852383146003761090258338668313285296245 * 24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogP6) / ((1 : Rat) - (q11EdgeS000G016082F03LogY ^ 2))))) = N3.frac (2144941306713671726026917316754329208835592848349370576191208699758412963368477346604545068999325750116707793316798465728954284637502739415126469176797549394333) (24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198521420845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4975360907148292331501786535404115688501639573767719741932727545510264392679729975785997177192611518978723961080243626789934701177997421528736262404145254760448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2144941306713671726026917316754329208835592848349370576191208699758412963368477346604545068999325750116707793316798465728954284637502739415126469176797549394333 : Int) * 1198521420845 + (1 : Int) * 24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240) * (4975360907148292331501786535404115688501639573767719741932727545510264392679729975785997177192611518978723961080243626789934701177997421528736262404145254760448 : Int) = (428988261346885594253264882846932910022959539965019962255618766898976650860028747557378170826670360971963743711494233449131081810980264644898132751952412638905 : Int) * 24876804535741461657508932677020578442508197868838598709663637727551321963398649878929985885963057594893619805401218133949673505889987107643681312020726273802240 * 1198521420845 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogP6) / ((1 : Rat) - (q11EdgeS000G016082F03LogY ^ 2))))) + ((q11EdgeS000G016082F03LogUp - q11EdgeS000G016082F03LogDown) / q11EdgeS000G016082F03LogDown)) = N3.frac (428988261346885594253264882846932910022959539965019962255618766898976650860028747557378170826670360971963743711494233449131081810980264644898132751952412638905) (4975360907148292331501786535404115688501639573767719741932727545510264392679729975785997177192611518978723961080243626789934701177997421528736262404145254760448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G016082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4975360907148292331501786535404115688501639573767719741932727545510264392679729975785997177192611518978723961080243626789934701177997421528736262404145254760448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (474487391199902756834200528660213059282459218384525274461052660513903083103154180124854772300015594385025402172111857108109922521400205757974268188871884800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((428988261346885594253264882846932910022959539965019962255618766898976650860028747557378170826670360971963743711494233449131081810980264644898132751952412638905 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 4975360907148292331501786535404115688501639573767719741932727545510264392679729975785997177192611518978723961080243626789934701177997421528736262404145254760448) * (474487391199902756834200528660213059282459218384525274461052660513903083103154180124854772300015594385025402172111857108109922521400205757974268188871884800000000000000000000 : Int) = (1685359495795911690171295736369993220362618243596658507602596792323772902404694508286975439306513262054826341601139086751045948981084892295848651452578633883368044843337770857 : Int) * 4975360907148292331501786535404115688501639573767719741932727545510264392679729975785997177192611518978723961080243626789934701177997421528736262404145254760448 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogP6) / ((1 : Rat) - (q11EdgeS000G016082F03LogY ^ 2))))) + ((q11EdgeS000G016082F03LogUp - q11EdgeS000G016082F03LogDown) / q11EdgeS000G016082F03LogDown)) + ((q11EdgeS000G016082F03LogK : Rat) * L2.hi)) = N3.frac (1685359495795911690171295736369993220362618243596658507602596792323772902404694508286975439306513262054826341601139086751045948981084892295848651452578633883368044843337770857) (474487391199902756834200528660213059282459218384525274461052660513903083103154180124854772300015594385025402172111857108109922521400205757974268188871884800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (67783913028557536690600075522887579897494174054932182065864665787700440443307740017836396042859370626432200310301693872587131788771457965424895455553126400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905419610674 : Int) * 67783913028557536690600075522887579897494174054932182065864665787700440443307740017836396042859370626432200310301693872587131788771457965424895455553126400000000000000000000 ≤ (240765642256502256122477419850357762085136439995720342079088570653564233900849779289823488844466310984506111405276402030279919258266506316276106336396109344412934828955197169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31434163429792577440828066643136968951789419911754364003413338656505027374729841567413430954628437119832356151697672936300331736275797572711242377238991293932976662216966144 rfl
  have hInt114 : (240765642256502256122477419850357762085136439995720342079088570653564233900849779289823488844466310984506111405276402030279919258266506316276106336396109344412934828955197169 : Int) * 1099511627776 < ((3905419610674 : Int)+1) * 67783913028557536690600075522887579897494174054932182065864665787700440443307740017836396042859370626432200310301693872587131788771457965424895455553126400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36349749598764959249772008879750610945704754143177818062451327131195413068577898450422965088230933506599844158604020936286800052495660392713653078314135106067023337783033855 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogP6) / ((1 : Rat) - (q11EdgeS000G016082F03LogY ^ 2))))) + ((q11EdgeS000G016082F03LogK : Rat) * L2.lo))) = N3.frac (3905419610674) 1099511627776 := root129_rdn_cert (3905419610674 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (474487391199902756834200528660213059282459218384525274461052660513903083103154180124854772300015594385025402172111857108109922521400205757974268188871884800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905419610676 : Int)-1) * 474487391199902756834200528660213059282459218384525274461052660513903083103154180124854772300015594385025402172111857108109922521400205757974268188871884800000000000000000000 < (1685359495795911690171295736369993220362618243596658507602596792323772902404694508286975439306513262054826341601139086751045948981084892295848651452578633883368044843337770857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180845452906131202211345777534078478378584658148268577627441307343074502911138884794412441239143209877075079714721636132092635477432779107126910670896879000875343963364524031 rfl
  have hInt118 : (1685359495795911690171295736369993220362618243596658507602596792323772902404694508286975439306513262054826341601139086751045948981084892295848651452578633883368044843337770857 : Int) * 1099511627776 ≤ (3905419610676 : Int) * 474487391199902756834200528660213059282459218384525274461052660513903083103154180124854772300015594385025402172111857108109922521400205757974268188871884800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293641938293771554622854751126134580903874560236256696833611353170828580192015295330442331060872384507950322457390220976017287043967426650847357517975005799124656036635475968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogP6) / ((1 : Rat) - (q11EdgeS000G016082F03LogY ^ 2))))) + ((q11EdgeS000G016082F03LogUp - q11EdgeS000G016082F03LogDown) / q11EdgeS000G016082F03LogDown)) + ((q11EdgeS000G016082F03LogK : Rat) * L2.hi))) = N3.frac (3905419610676) 1099511627776 := root129_rup_cert (3905419610676 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G016082F03LogPositive.lo = N3.frac (1952709805337) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G016082F03LogPositive.hi = N3.frac (976354902669) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905419610674 : Int) * 549755813888 = (1952709805337 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogP6) / ((1 : Rat) - (q11EdgeS000G016082F03LogY ^ 2))))) + ((q11EdgeS000G016082F03LogK : Rat) * L2.lo))) = q11EdgeS000G016082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905419610676 : Int) * 274877906944 = (976354902669 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082F03LogY * q11EdgeS000G016082F03LogP6) / ((1 : Rat) - (q11EdgeS000G016082F03LogY ^ 2))))) + ((q11EdgeS000G016082F03LogUp - q11EdgeS000G016082F03LogDown) / q11EdgeS000G016082F03LogDown)) + ((q11EdgeS000G016082F03LogK : Rat) * L2.hi))) = q11EdgeS000G016082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G016082F03LogValue : QI := ⟨((1952709805337 : Rat) / 549755813888), ((976354902669 : Rat) / 274877906944)⟩
theorem q11EdgeS000G016082F03LogValue_exact : logI q11EdgeS000G016082F03LogArgument = q11EdgeS000G016082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082F03LogArgument q11EdgeS000G016082F03LogK q11EdgeS000G016082F03LogPositive q11EdgeS000G016082F03LogValue q11EdgeS000G016082F03LogK_exact q11EdgeS000G016082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F03LogArgument = N3.frac (872318485469126342084892490196632333050404521) (25008009379714108465839870883494888025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt7 : (0 : Int) * 25008009379714108465839870883494888025000000 < (872318485469126342084892490196632333050404521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872318485469126342084892490196632333050404520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082F03LogPositive.lo = N3.frac (1952709805337) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G016082F03LogPositive.hi = N3.frac (976354902669) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G016082F03LogValue.lo = N3.frac (1952709805337) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G016082F03LogValue.hi = N3.frac (976354902669) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1952709805337 : Int) * 549755813888 = (1952709805337 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G016082F03LogPositive.lo = q11EdgeS000G016082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (976354902669 : Int) * 274877906944 = (976354902669 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G016082F03LogPositive.hi = q11EdgeS000G016082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082F03AtanMagnitude : Rat := ((29534682767160830536461 : Rat) / 144911394650000000000)
def q11EdgeS000G016082F03AtanReduced : Rat := ((144911394650000000000 : Rat) / 29534682767160830536461)
def q11EdgeS000G016082F03AtanRatio : Rat := ((144911394650000000000 : Rat) / 29534682767160830536461)
def q11EdgeS000G016082F03AtanDown : Rat := ((2697367103 : Rat) / 549755813888)
def q11EdgeS000G016082F03AtanUp : Rat := ((5394734207 : Rat) / 1099511627776)
def q11EdgeS000G016082F03AtanIndex : Nat := 0
theorem q11EdgeS000G016082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082F03AtanArgument = q11EdgeS000G016082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082F03AtanArgument = N3.frac (29534682767160830536461) (144911394650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (0 : Int) * 144911394650000000000 ≤ (29534682767160830536461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29534682767160830536461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082F03AtanMagnitude = N3.frac (29534682767160830536461) (144911394650000000000) := rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29534682767160830536461 : Int) * 144911394650000000000 = (29534682767160830536461 : Int) * 144911394650000000000 := rfl
  have hBridge11 : q11EdgeS000G016082F03AtanArgument = q11EdgeS000G016082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082F03AtanMagnitude = q11EdgeS000G016082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G016082F03AtanMagnitude = N3.frac (29534682767160830536461) (144911394650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (1 : Int) * 144911394650000000000 < (29534682767160830536461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29389771372510830536460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29534682767160830536461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29534682767160830536461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 144911394650000000000 * (29534682767160830536461 : Int) = (144911394650000000000 : Int) * 1 * (29534682767160830536461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082F03AtanMagnitude) = N3.frac (144911394650000000000) (29534682767160830536461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082F03AtanReduced = N3.frac (144911394650000000000) (29534682767160830536461) := rfl
  have hInt14 : (29534682767160830536461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29534682767160830536461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (144911394650000000000 : Int) * 29534682767160830536461 = (144911394650000000000 : Int) * 29534682767160830536461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082F03AtanMagnitude) = q11EdgeS000G016082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082F03AtanIndex_exact : atIdx q11EdgeS000G016082F03AtanReduced = q11EdgeS000G016082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G016082F03AtanReduced = N3.frac (144911394650000000000) (29534682767160830536461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29534682767160830536461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29534682767160830536460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (144911394650000000000 : Int) * 8 < (1 : Int) * 29534682767160830536461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28375391609960830536460 rfl
  have hBridge13 : q11EdgeS000G016082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082F03AtanIndex]
theorem q11EdgeS000G016082F03AtanRatio_exact : (q11EdgeS000G016082F03AtanReduced - (q11EdgeS000G016082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082F03AtanReduced * ((q11EdgeS000G016082F03AtanIndex : Rat) / 4)) = q11EdgeS000G016082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G016082F03AtanReduced = N3.frac (144911394650000000000) (29534682767160830536461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29534682767160830536461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29534682767160830536461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((144911394650000000000 : Int) * 1 - (0 : Int) * 29534682767160830536461) * (29534682767160830536461 : Int) = (144911394650000000000 : Int) * 29534682767160830536461 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082F03AtanReduced - ((q11EdgeS000G016082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (144911394650000000000) (29534682767160830536461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29534682767160830536461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144911394650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29534682767160830536461 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082F03AtanReduced * ((q11EdgeS000G016082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082F03AtanReduced * ((q11EdgeS000G016082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29534682767160830536461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29534682767160830536461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (144911394650000000000 : Int) * 1 * (29534682767160830536461 : Int) = (144911394650000000000 : Int) * 29534682767160830536461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082F03AtanReduced - ((q11EdgeS000G016082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082F03AtanReduced * ((q11EdgeS000G016082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (144911394650000000000) (29534682767160830536461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082F03AtanRatio = N3.frac (144911394650000000000) (29534682767160830536461) := rfl
  have hInt35 : (29534682767160830536461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29534682767160830536461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (144911394650000000000 : Int) * 29534682767160830536461 = (144911394650000000000 : Int) * 29534682767160830536461 := rfl
  have hBridge38 : ((q11EdgeS000G016082F03AtanReduced - ((q11EdgeS000G016082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082F03AtanReduced * ((q11EdgeS000G016082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082F03AtanDown_exact : rdn q11EdgeS000G016082F03AtanRatio = q11EdgeS000G016082F03AtanDown := by
  have hBridge1 : q11EdgeS000G016082F03AtanRatio = N3.frac (144911394650000000000) (29534682767160830536461) := rfl
  have hInt2 : 0 < (29534682767160830536461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5394734206 : Int) * 29534682767160830536461 ≤ (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27550571799984513115034 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 < ((5394734206 : Int)+1) * 29534682767160830536461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1984110967176317421426 rfl
  have hBridge5 : (rdn q11EdgeS000G016082F03AtanRatio) = N3.frac (5394734206) 1099511627776 := root129_rdn_cert (5394734206 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5394734206 : Int) * 549755813888 = (2697367103 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082F03AtanRatio) = q11EdgeS000G016082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082F03AtanUp_exact : rup q11EdgeS000G016082F03AtanRatio = q11EdgeS000G016082F03AtanUp := by
  have hBridge1 : q11EdgeS000G016082F03AtanRatio = N3.frac (144911394650000000000) (29534682767160830536461) := rfl
  have hInt2 : 0 < (29534682767160830536461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5394734207 : Int)-1) * 29534682767160830536461 < (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27550571799984513115033 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 ≤ (5394734207 : Int) * 29534682767160830536461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1984110967176317421427 rfl
  have hBridge5 : (rup q11EdgeS000G016082F03AtanRatio) = N3.frac (5394734207) 1099511627776 := root129_rup_cert (5394734207 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082F03AtanUp = N3.frac (5394734207) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5394734207 : Int) * 1099511627776 = (5394734207 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082F03AtanRatio) = q11EdgeS000G016082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082F03AtanH0 : Rat := ((8737718778542018800064007524711432737794446076043770822236754403613521554233299399017657488520893533384515258259752314437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G016082F03AtanH1 : Rat := ((9636833564327076615605490176474405751387795062189508317421037616967517094775149816257851946629947 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G016082F03AtanH2 : Rat := ((19131311903144967251808636400526036776590792635473571964410164678916301637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G016082F03AtanH3 : Rat := ((9042872063446571134758446790031999193543221549375 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G016082F03AtanH4 : Rat := ((3324480521836635110928503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G016082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082F03AtanP1 : Rat := ((7275789288346612609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G016082F03AtanP2 : Rat := ((52937109768419307559416005084717786881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G016082F03AtanP3 : Rat := ((385159256209094028362927595330285810330618028867529382529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G016082F03AtanP4 : Rat := ((2802337590633674874422890305120886653477436974288419719997964224014535708161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G016082F03AtanP5 : Rat := ((20389217824263546326989122475479064036412060470577908973500322560527735116105636655097346802049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G016082F03AtanP6 : Rat := ((148347652643542536840336493895600683640239248436377844557605499517501885449708906137031719100198495175148010435841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G016082F03AtanH6_exact : hsum (-q11EdgeS000G016082F03AtanDown ^ 2) 6 0 = q11EdgeS000G016082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2697367103 : Int) * (2697367103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03AtanDown ^ 2) = (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) := pow_two q11EdgeS000G016082F03AtanDown
  have hBridge8 : (q11EdgeS000G016082F03AtanDown ^ 2) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F03AtanDown ^ 2)) = N3.frac (-7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082F03AtanH5_exact : hsum (-q11EdgeS000G016082F03AtanDown ^ 2) 5 1 = q11EdgeS000G016082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2697367103 : Int) * (2697367103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03AtanDown ^ 2) = (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) := pow_two q11EdgeS000G016082F03AtanDown
  have hBridge8 : (q11EdgeS000G016082F03AtanDown ^ 2) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F03AtanDown ^ 2)) = N3.frac (-7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7275789288346612609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH6)) = q11EdgeS000G016082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F03AtanDown ^ 2) 5 0 q11EdgeS000G016082F03AtanH6 q11EdgeS000G016082F03AtanH5 q11EdgeS000G016082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4a124eab66fa28d9 : q11EdgeS000G016082F03AtanH4 = N3.frac (3324480521836635110928503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanH4_exact : hsum (-q11EdgeS000G016082F03AtanDown ^ 2) 4 2 = q11EdgeS000G016082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2697367103 : Int) * (2697367103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03AtanDown ^ 2) = (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) := pow_two q11EdgeS000G016082F03AtanDown
  have hBridge8 : (q11EdgeS000G016082F03AtanDown ^ 2) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F03AtanDown ^ 2)) = N3.frac (-7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F03AtanH4 = N3.frac (3324480521836635110928503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4a124eab66fa28d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7275789288346612609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-7275789288346612609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH5) = N3.frac (-7275789288346612609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-7275789288346612609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324480521836635110928503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH5)) = N3.frac (3324480521836635110928503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324480521836635110928503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324480521836635110928503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH5)) = q11EdgeS000G016082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F03AtanDown ^ 2) 4 1 q11EdgeS000G016082F03AtanH5 q11EdgeS000G016082F03AtanH4 q11EdgeS000G016082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_99051c380128d417 : q11EdgeS000G016082F03AtanH3 = N3.frac (9042872063446571134758446790031999193543221549375) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanH3_exact : hsum (-q11EdgeS000G016082F03AtanDown ^ 2) 3 3 = q11EdgeS000G016082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2697367103 : Int) * (2697367103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03AtanDown ^ 2) = (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) := pow_two q11EdgeS000G016082F03AtanDown
  have hBridge8 : (q11EdgeS000G016082F03AtanDown ^ 2) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F03AtanDown ^ 2)) = N3.frac (-7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F03AtanH3 = N3.frac (9042872063446571134758446790031999193543221549375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_99051c380128d417
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F03AtanH4 = N3.frac (3324480521836635110928503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4a124eab66fa28d9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7275789288346612609 : Int) * (3324480521836635110928503 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-24188219770095946693301771428855796837294327 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH4) = N3.frac (-24188219770095946693301771428855796837294327) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-24188219770095946693301771428855796837294327 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042872063446571134758446790031999193543221549375 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH4)) = N3.frac (9042872063446571134758446790031999193543221549375) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042872063446571134758446790031999193543221549375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042872063446571134758446790031999193543221549375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH4)) = q11EdgeS000G016082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F03AtanDown ^ 2) 3 2 q11EdgeS000G016082F03AtanH4 q11EdgeS000G016082F03AtanH3 q11EdgeS000G016082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_833ec9516be09558 : q11EdgeS000G016082F03AtanH2 = N3.frac (19131311903144967251808636400526036776590792635473571964410164678916301637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanH2_exact : hsum (-q11EdgeS000G016082F03AtanDown ^ 2) 2 4 = q11EdgeS000G016082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2697367103 : Int) * (2697367103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03AtanDown ^ 2) = (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) := pow_two q11EdgeS000G016082F03AtanDown
  have hBridge8 : (q11EdgeS000G016082F03AtanDown ^ 2) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F03AtanDown ^ 2)) = N3.frac (-7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F03AtanH2 = N3.frac (19131311903144967251808636400526036776590792635473571964410164678916301637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_833ec9516be09558
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F03AtanH3 = N3.frac (9042872063446571134758446790031999193543221549375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_99051c380128d417
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7275789288346612609 : Int) * (9042872063446571134758446790031999193543221549375 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-65794031695113392101369941175555520736287076547913300070493891069375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH3) = N3.frac (-65794031695113392101369941175555520736287076547913300070493891069375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-65794031695113392101369941175555520736287076547913300070493891069375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131311903144967251808636400526036776590792635473571964410164678916301637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH3)) = N3.frac (19131311903144967251808636400526036776590792635473571964410164678916301637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131311903144967251808636400526036776590792635473571964410164678916301637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131311903144967251808636400526036776590792635473571964410164678916301637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH3)) = q11EdgeS000G016082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F03AtanDown ^ 2) 2 3 q11EdgeS000G016082F03AtanH3 q11EdgeS000G016082F03AtanH2 q11EdgeS000G016082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_352b122887c857f4 : q11EdgeS000G016082F03AtanH1 = N3.frac (9636833564327076615605490176474405751387795062189508317421037616967517094775149816257851946629947) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanH1_exact : hsum (-q11EdgeS000G016082F03AtanDown ^ 2) 1 5 = q11EdgeS000G016082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2697367103 : Int) * (2697367103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03AtanDown ^ 2) = (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) := pow_two q11EdgeS000G016082F03AtanDown
  have hBridge8 : (q11EdgeS000G016082F03AtanDown ^ 2) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F03AtanDown ^ 2)) = N3.frac (-7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F03AtanH1 = N3.frac (9636833564327076615605490176474405751387795062189508317421037616967517094775149816257851946629947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_352b122887c857f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F03AtanH2 = N3.frac (19131311903144967251808636400526036776590792635473571964410164678916301637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_833ec9516be09558
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7275789288346612609 : Int) * (19131311903144967251808636400526036776590792635473571964410164678916301637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-139195394216920200174161907753203167375732036796171988466512074138308649224540291059031540933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH2) = N3.frac (-139195394216920200174161907753203167375732036796171988466512074138308649224540291059031540933) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-139195394216920200174161907753203167375732036796171988466512074138308649224540291059031540933 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636833564327076615605490176474405751387795062189508317421037616967517094775149816257851946629947 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH2)) = N3.frac (9636833564327076615605490176474405751387795062189508317421037616967517094775149816257851946629947) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636833564327076615605490176474405751387795062189508317421037616967517094775149816257851946629947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636833564327076615605490176474405751387795062189508317421037616967517094775149816257851946629947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH2)) = q11EdgeS000G016082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F03AtanDown ^ 2) 1 4 q11EdgeS000G016082F03AtanH2 q11EdgeS000G016082F03AtanH1 q11EdgeS000G016082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7b9e36faaa81d3b0 : q11EdgeS000G016082F03AtanH0 = N3.frac (8737718778542018800064007524711432737794446076043770822236754403613521554233299399017657488520893533384515258259752314437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanH0_exact : hsum (-q11EdgeS000G016082F03AtanDown ^ 2) 0 6 = q11EdgeS000G016082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2697367103 : Int) * (2697367103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F03AtanDown ^ 2) = (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) := pow_two q11EdgeS000G016082F03AtanDown
  have hBridge8 : (q11EdgeS000G016082F03AtanDown ^ 2) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F03AtanDown ^ 2)) = N3.frac (-7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F03AtanH0 = N3.frac (8737718778542018800064007524711432737794446076043770822236754403613521554233299399017657488520893533384515258259752314437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7b9e36faaa81d3b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F03AtanH1 = N3.frac (9636833564327076615605490176474405751387795062189508317421037616967517094775149816257851946629947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_352b122887c857f4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7275789288346612609 : Int) * (9636833564327076615605490176474405751387795062189508317421037616967517094775149816257851946629947 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-70115570420910050992407896415059620036904574646630847459141712009705813922026169570196162385359120762564870687201723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH1) = N3.frac (-70115570420910050992407896415059620036904574646630847459141712009705813922026169570196162385359120762564870687201723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-70115570420910050992407896415059620036904574646630847459141712009705813922026169570196162385359120762564870687201723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737718778542018800064007524711432737794446076043770822236754403613521554233299399017657488520893533384515258259752314437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH1)) = N3.frac (8737718778542018800064007524711432737794446076043770822236754403613521554233299399017657488520893533384515258259752314437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737718778542018800064007524711432737794446076043770822236754403613521554233299399017657488520893533384515258259752314437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737718778542018800064007524711432737794446076043770822236754403613521554233299399017657488520893533384515258259752314437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082F03AtanDown ^ 2)) * q11EdgeS000G016082F03AtanH1)) = q11EdgeS000G016082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F03AtanDown ^ 2) 0 5 q11EdgeS000G016082F03AtanH1 q11EdgeS000G016082F03AtanH0 q11EdgeS000G016082F03AtanH1_exact hBridge33
theorem q11EdgeS000G016082F03AtanP0_exact : (q11EdgeS000G016082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G016082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b6abd2b799cfd63b : q11EdgeS000G016082F03AtanP1 = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanP1_exact : (q11EdgeS000G016082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G016082F03AtanP1 = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b6abd2b799cfd63b
  have hBridge2 : q11EdgeS000G016082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2697367103 : Int) * (2697367103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F03AtanDown ^ 2) = (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) := pow_two q11EdgeS000G016082F03AtanDown
  have hBridge10 : (q11EdgeS000G016082F03AtanDown ^ 2) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7275789288346612609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F03AtanP0 * (q11EdgeS000G016082F03AtanDown ^ 2)) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7275789288346612609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (7275789288346612609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F03AtanP0 * (q11EdgeS000G016082F03AtanDown ^ 2)) = q11EdgeS000G016082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F03AtanDown ^ 2) 0 q11EdgeS000G016082F03AtanP0 q11EdgeS000G016082F03AtanP1 q11EdgeS000G016082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_23a3b109daadddee : q11EdgeS000G016082F03AtanP2 = N3.frac (52937109768419307559416005084717786881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanP2_exact : (q11EdgeS000G016082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G016082F03AtanP2 = N3.frac (52937109768419307559416005084717786881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_23a3b109daadddee
  have hBridge2 : q11EdgeS000G016082F03AtanP1 = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b6abd2b799cfd63b
  have hBridge3 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2697367103 : Int) * (2697367103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F03AtanDown ^ 2) = (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) := pow_two q11EdgeS000G016082F03AtanDown
  have hBridge10 : (q11EdgeS000G016082F03AtanDown ^ 2) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7275789288346612609 : Int) * (7275789288346612609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (52937109768419307559416005084717786881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F03AtanP1 * (q11EdgeS000G016082F03AtanDown ^ 2)) = N3.frac (52937109768419307559416005084717786881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52937109768419307559416005084717786881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (52937109768419307559416005084717786881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F03AtanP1 * (q11EdgeS000G016082F03AtanDown ^ 2)) = q11EdgeS000G016082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F03AtanDown ^ 2) 1 q11EdgeS000G016082F03AtanP1 q11EdgeS000G016082F03AtanP2 q11EdgeS000G016082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_43ac818bb47647ef : q11EdgeS000G016082F03AtanP3 = N3.frac (385159256209094028362927595330285810330618028867529382529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanP3_exact : (q11EdgeS000G016082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G016082F03AtanP3 = N3.frac (385159256209094028362927595330285810330618028867529382529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_43ac818bb47647ef
  have hBridge2 : q11EdgeS000G016082F03AtanP2 = N3.frac (52937109768419307559416005084717786881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_23a3b109daadddee
  have hBridge3 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2697367103 : Int) * (2697367103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F03AtanDown ^ 2) = (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) := pow_two q11EdgeS000G016082F03AtanDown
  have hBridge10 : (q11EdgeS000G016082F03AtanDown ^ 2) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52937109768419307559416005084717786881 : Int) * (7275789288346612609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (385159256209094028362927595330285810330618028867529382529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F03AtanP2 * (q11EdgeS000G016082F03AtanDown ^ 2)) = N3.frac (385159256209094028362927595330285810330618028867529382529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (385159256209094028362927595330285810330618028867529382529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (385159256209094028362927595330285810330618028867529382529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F03AtanP2 * (q11EdgeS000G016082F03AtanDown ^ 2)) = q11EdgeS000G016082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F03AtanDown ^ 2) 2 q11EdgeS000G016082F03AtanP2 q11EdgeS000G016082F03AtanP3 q11EdgeS000G016082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2b3f2af1fd996926 : q11EdgeS000G016082F03AtanP4 = N3.frac (2802337590633674874422890305120886653477436974288419719997964224014535708161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanP4_exact : (q11EdgeS000G016082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G016082F03AtanP4 = N3.frac (2802337590633674874422890305120886653477436974288419719997964224014535708161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2b3f2af1fd996926
  have hBridge2 : q11EdgeS000G016082F03AtanP3 = N3.frac (385159256209094028362927595330285810330618028867529382529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_43ac818bb47647ef
  have hBridge3 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2697367103 : Int) * (2697367103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F03AtanDown ^ 2) = (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) := pow_two q11EdgeS000G016082F03AtanDown
  have hBridge10 : (q11EdgeS000G016082F03AtanDown ^ 2) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (385159256209094028362927595330285810330618028867529382529 : Int) * (7275789288346612609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2802337590633674874422890305120886653477436974288419719997964224014535708161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F03AtanP3 * (q11EdgeS000G016082F03AtanDown ^ 2)) = N3.frac (2802337590633674874422890305120886653477436974288419719997964224014535708161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2802337590633674874422890305120886653477436974288419719997964224014535708161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2802337590633674874422890305120886653477436974288419719997964224014535708161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F03AtanP3 * (q11EdgeS000G016082F03AtanDown ^ 2)) = q11EdgeS000G016082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F03AtanDown ^ 2) 3 q11EdgeS000G016082F03AtanP3 q11EdgeS000G016082F03AtanP4 q11EdgeS000G016082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eadefb0a3a9f3494 : q11EdgeS000G016082F03AtanP5 = N3.frac (20389217824263546326989122475479064036412060470577908973500322560527735116105636655097346802049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanP5_exact : (q11EdgeS000G016082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G016082F03AtanP5 = N3.frac (20389217824263546326989122475479064036412060470577908973500322560527735116105636655097346802049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eadefb0a3a9f3494
  have hBridge2 : q11EdgeS000G016082F03AtanP4 = N3.frac (2802337590633674874422890305120886653477436974288419719997964224014535708161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2b3f2af1fd996926
  have hBridge3 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2697367103 : Int) * (2697367103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F03AtanDown ^ 2) = (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) := pow_two q11EdgeS000G016082F03AtanDown
  have hBridge10 : (q11EdgeS000G016082F03AtanDown ^ 2) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2802337590633674874422890305120886653477436974288419719997964224014535708161 : Int) * (7275789288346612609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (20389217824263546326989122475479064036412060470577908973500322560527735116105636655097346802049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F03AtanP4 * (q11EdgeS000G016082F03AtanDown ^ 2)) = N3.frac (20389217824263546326989122475479064036412060470577908973500322560527735116105636655097346802049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20389217824263546326989122475479064036412060470577908973500322560527735116105636655097346802049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (20389217824263546326989122475479064036412060470577908973500322560527735116105636655097346802049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F03AtanP4 * (q11EdgeS000G016082F03AtanDown ^ 2)) = q11EdgeS000G016082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F03AtanDown ^ 2) 4 q11EdgeS000G016082F03AtanP4 q11EdgeS000G016082F03AtanP5 q11EdgeS000G016082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_53e8960bd61d1ea8 : q11EdgeS000G016082F03AtanP6 = N3.frac (148347652643542536840336493895600683640239248436377844557605499517501885449708906137031719100198495175148010435841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanP6_exact : (q11EdgeS000G016082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G016082F03AtanP6 = N3.frac (148347652643542536840336493895600683640239248436377844557605499517501885449708906137031719100198495175148010435841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_53e8960bd61d1ea8
  have hBridge2 : q11EdgeS000G016082F03AtanP5 = N3.frac (20389217824263546326989122475479064036412060470577908973500322560527735116105636655097346802049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eadefb0a3a9f3494
  have hBridge3 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2697367103 : Int) * (2697367103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7275789288346612609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F03AtanDown ^ 2) = (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanDown) := pow_two q11EdgeS000G016082F03AtanDown
  have hBridge10 : (q11EdgeS000G016082F03AtanDown ^ 2) = N3.frac (7275789288346612609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20389217824263546326989122475479064036412060470577908973500322560527735116105636655097346802049 : Int) * (7275789288346612609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (148347652643542536840336493895600683640239248436377844557605499517501885449708906137031719100198495175148010435841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F03AtanP5 * (q11EdgeS000G016082F03AtanDown ^ 2)) = N3.frac (148347652643542536840336493895600683640239248436377844557605499517501885449708906137031719100198495175148010435841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148347652643542536840336493895600683640239248436377844557605499517501885449708906137031719100198495175148010435841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (148347652643542536840336493895600683640239248436377844557605499517501885449708906137031719100198495175148010435841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F03AtanP5 * (q11EdgeS000G016082F03AtanDown ^ 2)) = q11EdgeS000G016082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F03AtanDown ^ 2) 5 q11EdgeS000G016082F03AtanP5 q11EdgeS000G016082F03AtanP6 q11EdgeS000G016082F03AtanP5_exact hBridge19
def q11EdgeS000G016082F03AtanSeries : QI := ⟨((92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097 : Rat) / (45045 * 2 ^ 507)), ((92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G016082F03AtanShifted : QI := ⟨((92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097 : Rat) / (45045 * 2 ^ 507)), ((92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G016082F03AtanPositive : QI := ⟨((563696961381339823524180112576550921893182598065350649167903201228206556745346767974137613645859969509464302685899153996387391750297267520421038166281866459973539300101221 : Rat) / (859165191650390625 * 2 ^ 507)), ((563696961381667228029338993992598749616195227554338927085993758510449593950770005087453645481132401996663083083190459634653117990784817453422529378835822681921319860712347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G016082F03AtanValue : QI := ⟨((1721714135261 : Rat) / 1099511627776), ((1721714135263 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_035010b36728b68a : q11EdgeS000G016082F03AtanSeries.lo = N3.frac (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb81e6984af050aa : q11EdgeS000G016082F03AtanSeries.hi = N3.frac (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanSeries_exact : atser q11EdgeS000G016082F03AtanRatio = q11EdgeS000G016082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082F03AtanRatio q11EdgeS000G016082F03AtanDown q11EdgeS000G016082F03AtanUp q11EdgeS000G016082F03AtanH0 q11EdgeS000G016082F03AtanP6 q11EdgeS000G016082F03AtanSeries
    q11EdgeS000G016082F03AtanDown_exact q11EdgeS000G016082F03AtanUp_exact q11EdgeS000G016082F03AtanH0_exact q11EdgeS000G016082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F03AtanDown = N3.frac (2697367103) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G016082F03AtanUp = N3.frac (5394734207) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G016082F03AtanH0 = N3.frac (8737718778542018800064007524711432737794446076043770822236754403613521554233299399017657488520893533384515258259752314437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7b9e36faaa81d3b0
  have hBridge7 : q11EdgeS000G016082F03AtanP6 = N3.frac (148347652643542536840336493895600683640239248436377844557605499517501885449708906137031719100198495175148010435841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_53e8960bd61d1ea8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (2697367103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2697367103 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2697367103 : Int) * (8737718778542018800064007524711432737794446076043770822236754403613521554233299399017657488520893533384515258259752314437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (23568835188504583814500188191501078234923963621627903803972682205797497366370332186059899825657858345116823707231404921890475766011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanH0) = N3.frac (23568835188504583814500188191501078234923963621627903803972682205797497366370332186059899825657858345116823707231404921890475766011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2697367103 : Int) * (148347652643542536840336493895600683640239248436377844557605499517501885449708906137031719100198495175148010435841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (400148078047962624254289222084353600475491635781729786387732662850391958552519164340144169168412181655548466505538205538623 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanP6) = N3.frac (400148078047962624254289222084353600475491635781729786387732662850391958552519164340144169168412181655548466505538205538623) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (400148078047962624254289222084353600475491635781729786387732662850391958552519164340144169168412181655548466505538205538623 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (400148078047962624254289222084353600475491635781729786387732662850391958552519164340144169168412181655548466505538205538623 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanP6) / (13 : Rat)) = N3.frac (400148078047962624254289222084353600475491635781729786387732662850391958552519164340144169168412181655548466505538205538623) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((23568835188504583814500188191501078234923963621627903803972682205797497366370332186059899825657858345116823707231404921890475766011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (400148078047962624254289222084353600475491635781729786387732662850391958552519164340144169168412181655548466505538205538623 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanH0) - ((q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanP6) / (13 : Rat))) = N3.frac (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((23568835188504583814500188191501078234923963621627903803972682205797497366370332186059899825657858345116823707231404921890475766011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (400148078047962624254289222084353600475491635781729786387732662850391958552519164340144169168412181655548466505538205538623 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (92602163542281305555159518588238021915206279549926968438679512616551749269310970222162734198005630180884661571798215609800581731447599467087622045412226487 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanH0) + ((q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanP6) / (13 : Rat))) = N3.frac (92602163542281305555159518588238021915206279549926968438679512616551749269310970222162734198005630180884661571798215609800581731447599467087622045412226487) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5394734207 : Int) * 549755813888 - (2697367103 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G016082F03AtanUp - q11EdgeS000G016082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((92602163542281305555159518588238021915206279549926968438679512616551749269310970222162734198005630180884661571798215609800581731447599467087622045412226487 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanH0) + ((q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G016082F03AtanUp - q11EdgeS000G016082F03AtanDown)) = N3.frac (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082F03AtanSeries.lo = N3.frac (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_035010b36728b68a
  have hBridge52 : q11EdgeS000G016082F03AtanSeries.hi = N3.frac (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb81e6984af050aa
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanH0) - ((q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanP6) / (13 : Rat))) = q11EdgeS000G016082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanH0) + ((q11EdgeS000G016082F03AtanDown * q11EdgeS000G016082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G016082F03AtanUp - q11EdgeS000G016082F03AtanDown)) = q11EdgeS000G016082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_43b45e4ab6a930a7 : q11EdgeS000G016082F03AtanShifted.lo = N3.frac (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc5f674407b41b43 : q11EdgeS000G016082F03AtanShifted.hi = N3.frac (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanShifted_exact : atanS q11EdgeS000G016082F03AtanReduced = q11EdgeS000G016082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082F03AtanReduced q11EdgeS000G016082F03AtanRatio q11EdgeS000G016082F03AtanIndex q11EdgeS000G016082F03AtanSeries q11EdgeS000G016082F03AtanShifted
    q11EdgeS000G016082F03AtanIndex_exact q11EdgeS000G016082F03AtanRatio_exact q11EdgeS000G016082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F03AtanSeries.lo = N3.frac (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_035010b36728b68a
  have hBridge5 : q11EdgeS000G016082F03AtanSeries.hi = N3.frac (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb81e6984af050aa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082F03AtanSeries.lo) = N3.frac (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082F03AtanSeries.hi) = N3.frac (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082F03AtanShifted.lo = N3.frac (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43b45e4ab6a930a7
  have hBridge17 : q11EdgeS000G016082F03AtanShifted.hi = N3.frac (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc5f674407b41b43
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082F03AtanSeries.lo) = q11EdgeS000G016082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082F03AtanSeries.hi) = q11EdgeS000G016082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_54c4bb76fbf38ed4 : q11EdgeS000G016082F03AtanPositive.lo = N3.frac (563696961381339823524180112576550921893182598065350649167903201228206556745346767974137613645859969509464302685899153996387391750297267520421038166281866459973539300101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a441a12b2a21293 : q11EdgeS000G016082F03AtanPositive.hi = N3.frac (563696961381667228029338993992598749616195227554338927085993758510449593950770005087453645481132401996663083083190459634653117990784817453422529378835822681921319860712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G016082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F03AtanPositive_exact : atanP q11EdgeS000G016082F03AtanMagnitude = q11EdgeS000G016082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082F03AtanMagnitude q11EdgeS000G016082F03AtanReduced q11EdgeS000G016082F03AtanShifted q11EdgeS000G016082F03AtanPositive
    q11EdgeS000G016082F03AtanReduced_exact q11EdgeS000G016082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F03AtanMagnitude = N3.frac (29534682767160830536461) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (1 : Int) * 144911394650000000000 < (29534682767160830536461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29389771372510830536460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082F03AtanShifted.lo = N3.frac (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43b45e4ab6a930a7
  have hBridge24 : q11EdgeS000G016082F03AtanShifted.hi = N3.frac (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc5f674407b41b43
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (92602163559446730780865557414237051116382204384209879002198021587554035065981486576549494739792640485144304618782395799298111190471702746442302320268408247 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563696961381339823524180112576550921893182598065350649167903201228206556745346767974137613645859969509464302685899153996387391750297267520421038166281866459973539300101221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082F03AtanShifted.hi) = N3.frac (563696961381339823524180112576550921893182598065350649167903201228206556745346767974137613645859969509464302685899153996387391750297267520421038166281866459973539300101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (92602163542281305555159518585464995734333898563844744129634942165256592233343582802495746844452413908115703762921016517463485312574648594204242281029569097 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563696961381667228029338993992598749616195227554338927085993758510449593950770005087453645481132401996663083083190459634653117990784817453422529378835822681921319860712347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082F03AtanShifted.lo) = N3.frac (563696961381667228029338993992598749616195227554338927085993758510449593950770005087453645481132401996663083083190459634653117990784817453422529378835822681921319860712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082F03AtanPositive.lo = N3.frac (563696961381339823524180112576550921893182598065350649167903201228206556745346767974137613645859969509464302685899153996387391750297267520421038166281866459973539300101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54c4bb76fbf38ed4
  have hBridge46 : q11EdgeS000G016082F03AtanPositive.hi = N3.frac (563696961381667228029338993992598749616195227554338927085993758510449593950770005087453645481132401996663083083190459634653117990784817453422529378835822681921319860712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a441a12b2a21293
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (563696961381339823524180112576550921893182598065350649167903201228206556745346767974137613645859969509464302685899153996387391750297267520421038166281866459973539300101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563696961381339823524180112576550921893182598065350649167903201228206556745346767974137613645859969509464302685899153996387391750297267520421038166281866459973539300101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082F03AtanShifted.hi) = q11EdgeS000G016082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (563696961381667228029338993992598749616195227554338927085993758510449593950770005087453645481132401996663083083190459634653117990784817453422529378835822681921319860712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563696961381667228029338993992598749616195227554338927085993758510449593950770005087453645481132401996663083083190459634653117990784817453422529378835822681921319860712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082F03AtanShifted.lo) = q11EdgeS000G016082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082F03AtanValue_exact : atanI q11EdgeS000G016082F03AtanArgument = q11EdgeS000G016082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082F03AtanArgument q11EdgeS000G016082F03AtanMagnitude q11EdgeS000G016082F03AtanPositive q11EdgeS000G016082F03AtanValue
    q11EdgeS000G016082F03AtanMagnitude_exact q11EdgeS000G016082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F03AtanArgument = N3.frac (29534682767160830536461) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (0 : Int) * 144911394650000000000 ≤ (29534682767160830536461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29534682767160830536461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082F03AtanPositive.lo = N3.frac (563696961381339823524180112576550921893182598065350649167903201228206556745346767974137613645859969509464302685899153996387391750297267520421038166281866459973539300101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54c4bb76fbf38ed4
  have hBridge10 : q11EdgeS000G016082F03AtanPositive.hi = N3.frac (563696961381667228029338993992598749616195227554338927085993758510449593950770005087453645481132401996663083083190459634653117990784817453422529378835822681921319860712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a441a12b2a21293
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1721714135261 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (563696961381339823524180112576550921893182598065350649167903201228206556745346767974137613645859969509464302685899153996387391750297267520421038166281866459973539300101221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 129204571999810737413878046816064441945879552026569692873970349780804118513038218759773061568854360079173280726791991389327790440568497189005419277937745742201263275114496 rfl
  have hInt13 : (563696961381339823524180112576550921893182598065350649167903201228206556745346767974137613645859969509464302685899153996387391750297267520421038166281866459973539300101221 : Int) * 1099511627776 < ((1721714135261 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 230780486429587969946337114056980489234781192514469988381583506849787548623310817677524060767132829273516393800859237611185371964483767288746493625537454257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G016082F03AtanPositive.lo) = N3.frac (1721714135261) 1099511627776 := root129_rdn_cert (1721714135261 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1721714135263 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (563696961381667228029338993992598749616195227554338927085993758510449593950770005087453645481132401996663083083190459634653117990784817453422529378835822681921319860712347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 129204573978849525315765834341455414808699328588355046792428991327245984854014710639904875651862487834207049781016054698077490732065577261813918196909887210190240871350271 rfl
  have hInt17 : (563696961381667228029338993992598749616195227554338927085993758510449593950770005087453645481132401996663083083190459634653117990784817453422529378835822681921319860712347 : Int) * 1099511627776 ≤ (1721714135263 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 230780484450549182044449326531589516371961415952684634463124865303345682282334325797392246684124701518482624746635174302435671672986687215937994706565312789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G016082F03AtanPositive.hi) = N3.frac (1721714135263) 1099511627776 := root129_rup_cert (1721714135263 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082F03AtanValue.lo = N3.frac (1721714135261) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G016082F03AtanValue.hi = N3.frac (1721714135263) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721714135261 : Int) * 1099511627776 = (1721714135261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082F03AtanPositive.lo) = q11EdgeS000G016082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721714135263 : Int) * 1099511627776 = (1721714135263 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082F03AtanPositive.hi) = q11EdgeS000G016082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082F03 : EV := ⟨⟨((1272217898211 : Rat) / 274877906944), ((5088871592851 : Rat) / 1099511627776)⟩, ⟨((1952709805337 : Rat) / 1099511627776), ((976354902669 : Rat) / 549755813888)⟩, ⟨((1721714135261 : Rat) / 1099511627776), ((1721714135263 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G016082F03AtU_exact : edge q11EdgeS000G016082F03U q11EdgeS000G016082Y = q11EdgeS000G016082F03 := by
  refine q11Edge082_exact q11EdgeS000G016082F03U q11EdgeS000G016082Y q11EdgeS000G016082F03LogArgument q11EdgeS000G016082F03AtanArgument q11EdgeS000G016082F03LogValue q11EdgeS000G016082F03AtanValue q11EdgeS000G016082F03
    q11EdgeS000G016082F03LogArgument_exact q11EdgeS000G016082F03AtanArgument_exact q11EdgeS000G016082F03LogValue_exact q11EdgeS000G016082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F03U = N3.frac (29534682767160830536461) (5000800873831521445000) := rfl
  have hBridge5 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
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
  have hInt17 : 0 < (5000800873831521445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000800873831521444999 rfl
  have hInt18 : (0 : Int) * 5000800873831521445000 ≤ (29534682767160830536461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29534682767160830536461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082F03LogValue.lo = N3.frac (1952709805337) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G016082F03LogValue.hi = N3.frac (976354902669) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1952709805337 : Int) * (1099511627776 : Int) = (1952709805337 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.lo) = N3.frac (1952709805337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (976354902669 : Int) * (549755813888 : Int) = (976354902669 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.hi) = N3.frac (976354902669) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082F03AtanValue.lo = N3.frac (1721714135261) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G016082F03AtanValue.hi = N3.frac (1721714135263) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1952709805337 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853198177561 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.lo) - (1 : Rat)) = N3.frac (853198177561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29534682767160830536461 : Int) * (853198177561 : Int) * (5498438708970139345970601656320000 : Int) = (25198937511783893111891683162551621 : Int) * 5000800873831521445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.lo) - (1 : Rat))) = N3.frac (25198937511783893111891683162551621) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (1721714135261 : Int) * (8591310482765842728079065088 : Int) = (389837494577016018365078125 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082F03AtanValue.lo) = N3.frac (389837494577016018365078125) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25198937511783893111891683162551621 : Int) * 8591310482765842728079065088 + (389837494577016018365078125 : Int) * 5498438708970139345970601656320000) * (5498438708970139345970601656320000 : Int) = (25448433508313183363645333162551621 : Int) * 5498438708970139345970601656320000 * 8591310482765842728079065088 := rfl
  have hBridge57 : ((q11EdgeS000G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F03AtanValue.lo)) = N3.frac (25448433508313183363645333162551621) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((976354902669 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426599088781 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.hi) - (1 : Rat)) = N3.frac (426599088781) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749219354485069672985300828160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29534682767160830536461 : Int) * (426599088781 : Int) * (2749219354485069672985300828160000 : Int) = (12599468755906713897329421996544041 : Int) * 5000800873831521445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.hi) - (1 : Rat))) = N3.frac (12599468755906713897329421996544041) (2749219354485069672985300828160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (1721714135263 : Int) * (8591310482765842728079065088 : Int) = (389837494577468866473359375 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082F03AtanValue.hi) = N3.frac (389837494577468866473359375) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749219354485069672985300828160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749219354485069672985300828160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12599468755906713897329421996544041 : Int) * 8591310482765842728079065088 + (389837494577468866473359375 : Int) * 2749219354485069672985300828160000) * (2749219354485069672985300828160000 : Int) = (12724216754171503934600896996544041 : Int) * 2749219354485069672985300828160000 * 8591310482765842728079065088 := rfl
  have hBridge77 : ((q11EdgeS000G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F03AtanValue.hi)) = N3.frac (12724216754171503934600896996544041) (2749219354485069672985300828160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5498438708970139345970601656320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5088871592844 : Int) * 5498438708970139345970601656320000 ≤ (25448433508313183363645333162551621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2750703799991162708783751963344896 rfl
  have hInt80 : (25448433508313183363645333162551621 : Int) * 1099511627776 < ((5088871592844 : Int)+1) * 5498438708970139345970601656320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2747734908978976637186849692975103 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F03AtanValue.lo))) = N3.frac (5088871592844) 1099511627776 := root129_rdn_cert (5088871592844 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749219354485069672985300828160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5088871592851 : Int)-1) * 2749219354485069672985300828160000 < (12724216754171503934600896996544041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1276231099084465544844631726882815 rfl
  have hInt84 : (12724216754171503934600896996544041 : Int) * 1099511627776 ≤ (5088871592851 : Int) * 2749219354485069672985300828160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1472988255400604128140669101277184 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F03AtanValue.hi))) = N3.frac (5088871592851) 1099511627776 := root129_rup_cert (5088871592851 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082F03.g.lo = N3.frac (1272217898211) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5088871592844 : Int) * 274877906944 = (1272217898211 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F03AtanValue.lo))) = q11EdgeS000G016082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082F03.g.hi = N3.frac (5088871592851) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5088871592851 : Int) * 1099511627776 = (5088871592851 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F03AtanValue.hi))) = q11EdgeS000G016082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082F03.l.lo = N3.frac (1952709805337) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1952709805337 : Int) * 1099511627776 = (1952709805337 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.lo) = q11EdgeS000G016082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082F03.l.hi = N3.frac (976354902669) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (976354902669 : Int) * 549755813888 = (976354902669 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F03LogValue.hi) = q11EdgeS000G016082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082F03.a.lo = N3.frac (1721714135261) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1721714135261 : Int) * 1099511627776 = (1721714135261 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G016082F03AtanValue.lo = q11EdgeS000G016082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082F03.a.hi = N3.frac (1721714135263) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1721714135263 : Int) * 1099511627776 = (1721714135263 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G016082F03AtanValue.hi = q11EdgeS000G016082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082F03_exact : edge (q11EdgeS000G016082X + frequencyEdge 3) q11EdgeS000G016082Y = q11EdgeS000G016082F03 := by
  rw [q11EdgeS000G016082F03U_exact]
  exact q11EdgeS000G016082F03AtU_exact

end Li2Lean.P0.Q11Data
end
