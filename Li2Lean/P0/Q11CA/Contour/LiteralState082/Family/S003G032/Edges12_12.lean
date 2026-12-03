/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G032.Coordinates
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
def q11EdgeS003G032082F03U : Rat := ((7554031974024237956181 : Rat) / 1301057368805372845000)
def q11EdgeS003G032082F03LogArgument : Rat := ((57398086499270844938532582341107832076104761 : Rat) / 1692750276922759972597369339463394025000000)
def q11EdgeS003G032082F03AtanArgument : Rat := ((7554031974024237956181 : Rat) / 578521766825000000000)
theorem q11EdgeS003G032082F03U_exact : q11EdgeS003G032082X + frequencyEdge 3 = q11EdgeS003G032082F03U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 2 + (7 : Int) * 1301057368805372845000) * (1301057368805372845000 : Int) = (7554031974024237956181 : Int) * 1301057368805372845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G032082X + frequencyEdge 3) = N3.frac (7554031974024237956181) (1301057368805372845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082F03U = N3.frac (7554031974024237956181) (1301057368805372845000) := rfl
  have hInt9 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7554031974024237956181 : Int) * 1301057368805372845000 = (7554031974024237956181 : Int) * 1301057368805372845000 := rfl
  have hBridge12 : (q11EdgeS003G032082X + frequencyEdge 3) = q11EdgeS003G032082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082F03LogArgument_exact : q11EdgeS003G032082F03U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082F03LogArgument := by
  have hBridge1 : q11EdgeS003G032082F03U = N3.frac (7554031974024237956181) (1301057368805372845000) := rfl
  have hInt2 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7554031974024237956181 : Int) * (7554031974024237956181 : Int) * (1692750276922759972597369339463394025000000 : Int) = (57063399064580525267951957341107832076104761 : Int) * 1301057368805372845000 * 1301057368805372845000 := rfl
  have hBridge6 : (q11EdgeS003G032082F03U * q11EdgeS003G032082F03U) = N3.frac (57063399064580525267951957341107832076104761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03U ^ 2) = (q11EdgeS003G032082F03U * q11EdgeS003G032082F03U) := pow_two q11EdgeS003G032082F03U
  have hBridge8 : (q11EdgeS003G032082F03U ^ 2) = N3.frac (57063399064580525267951957341107832076104761) (1692750276922759972597369339463394025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt10 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115704353365000000 : Int) * (115704353365000000 : Int) * (67710011076910398903894773578535761 : Int) = (13387497387612786823225000000000000 : Int) * 260211473761074569 * 260211473761074569 := rfl
  have hBridge14 : (q11EdgeS003G032082Y * q11EdgeS003G032082Y) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G032082Y ^ 2) = (q11EdgeS003G032082Y * q11EdgeS003G032082Y) := pow_two q11EdgeS003G032082Y
  have hBridge16 : (q11EdgeS003G032082Y ^ 2) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := hBridge15.trans hBridge14
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((57063399064580525267951957341107832076104761 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 1692750276922759972597369339463394025000000) * (1692750276922759972597369339463394025000000 : Int) = (57398086499270844938532582341107832076104761 : Int) * 1692750276922759972597369339463394025000000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082F03U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (57398086499270844938532582341107832076104761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082F03LogArgument = N3.frac (57398086499270844938532582341107832076104761) (1692750276922759972597369339463394025000000) := rfl
  have hInt23 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57398086499270844938532582341107832076104761 : Int) * 1692750276922759972597369339463394025000000 = (57398086499270844938532582341107832076104761 : Int) * 1692750276922759972597369339463394025000000 := rfl
  have hBridge26 : ((q11EdgeS003G032082F03U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082F03AtanArgument_exact : q11EdgeS003G032082F03U / q11EdgeS003G032082Y = q11EdgeS003G032082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G032082F03U = N3.frac (7554031974024237956181) (1301057368805372845000) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7554031974024237956181 : Int) * 260211473761074569 * (578521766825000000000 : Int) = (7554031974024237956181 : Int) * 1301057368805372845000 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082F03U / q11EdgeS003G032082Y) = N3.frac (7554031974024237956181) (578521766825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082F03AtanArgument = N3.frac (7554031974024237956181) (578521766825000000000) := rfl
  have hInt10 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7554031974024237956181 : Int) * 578521766825000000000 = (7554031974024237956181 : Int) * 578521766825000000000 := rfl
  have hBridge13 : (q11EdgeS003G032082F03U / q11EdgeS003G032082Y) = q11EdgeS003G032082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082F03LogK : Int := 5
def q11EdgeS003G032082F03LogDown : Rat := ((1165076303235 : Rat) / 1099511627776)
def q11EdgeS003G032082F03LogUp : Rat := ((291269075809 : Rat) / 274877906944)
def q11EdgeS003G032082F03LogY : Rat := ((65564675459 : Rat) / 2264587931011)
theorem q11EdgeS003G032082F03LogK_exact : logRed q11EdgeS003G032082F03LogArgument = q11EdgeS003G032082F03LogK := by
  have hBridge1 : q11EdgeS003G032082F03LogArgument = N3.frac (57398086499270844938532582341107832076104761) (1692750276922759972597369339463394025000000) := rfl
  have hInt2 : (1692750276922759972597369339463394025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-100573385250180581521427840017374670463159 : Int) * 57398086499270844938532582341107832076104761 + (3410260771960141998759485551978477421088579 : Int) * 1692750276922759972597369339463394025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082F03LogArgument.num = (57398086499270844938532582341107832076104761 : Int) ∧ q11EdgeS003G032082F03LogArgument.den = (1692750276922759972597369339463394025000000 : Nat) := N3.canonical hInt2 (-100573385250180581521427840017374670463159) (3410260771960141998759485551978477421088579) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 57398086499270844938532582341107832076104761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57398086499270844938532582341107832076104761 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57398086499270844938532582341107832076104761 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1692750276922759972597369339463394025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1692750276922759972597369339463394025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1692750276922759972597369339463394025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54168008861528319123115818862828608800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57398086499270844938532582341107832076104761 : Int) * 1 * (54168008861528319123115818862828608800000000 : Int) = (57398086499270844938532582341107832076104761 : Int) * 1692750276922759972597369339463394025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082F03LogArgument / pow2z (5 : Int)) = N3.frac (57398086499270844938532582341107832076104761) (54168008861528319123115818862828608800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (54168008861528319123115818862828608800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54168008861528319123115818862828608799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57398086499270844938532582341107832076104761 : Int) * 3 ≤ (4 : Int) * 54168008861528319123115818862828608800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44477775948300741676865528427990938971685717 rfl
  have hBridge42 : (q11EdgeS003G032082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (54168008861528319123115818862828608800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54168008861528319123115818862828608799999999 rfl
  have hInt45 : (2 : Int) * 54168008861528319123115818862828608800000000 ≤ (57398086499270844938532582341107832076104761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63858241774755896569366109297666278628314283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G032082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G032082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57398086499270844938532582341107832076104761 : Int) - (Nat.log2 1692750276922759972597369339463394025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G032082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G032082F03LogDown_exact : rdn (q11EdgeS003G032082F03LogArgument / pow2z q11EdgeS003G032082F03LogK) = q11EdgeS003G032082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G032082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G032082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F03LogArgument = N3.frac (57398086499270844938532582341107832076104761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54168008861528319123115818862828608800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57398086499270844938532582341107832076104761 : Int) * 1 * (54168008861528319123115818862828608800000000 : Int) = (57398086499270844938532582341107832076104761 : Int) * 1692750276922759972597369339463394025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F03LogArgument / pow2z q11EdgeS003G032082F03LogK) = N3.frac (57398086499270844938532582341107832076104761) (54168008861528319123115818862828608800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54168008861528319123115818862828608800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1165076303235 : Int) * 54168008861528319123115818862828608800000000 ≤ (57398086499270844938532582341107832076104761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50801099241715199229988229038421812613441536 rfl
  have hInt18 : (57398086499270844938532582341107832076104761 : Int) * 1099511627776 < ((1165076303235 : Int)+1) * 54168008861528319123115818862828608800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3366909619813119893127589824406796186558463 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082F03LogArgument / pow2z q11EdgeS003G032082F03LogK)) = N3.frac (1165076303235) 1099511627776 := root129_rdn_cert (1165076303235 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082F03LogDown = N3.frac (1165076303235) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1165076303235 : Int) * 1099511627776 = (1165076303235 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082F03LogArgument / pow2z q11EdgeS003G032082F03LogK)) = q11EdgeS003G032082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082F03LogUp_exact : rup (q11EdgeS003G032082F03LogArgument / pow2z q11EdgeS003G032082F03LogK) = q11EdgeS003G032082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G032082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G032082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F03LogArgument = N3.frac (57398086499270844938532582341107832076104761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54168008861528319123115818862828608800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57398086499270844938532582341107832076104761 : Int) * 1 * (54168008861528319123115818862828608800000000 : Int) = (57398086499270844938532582341107832076104761 : Int) * 1692750276922759972597369339463394025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F03LogArgument / pow2z q11EdgeS003G032082F03LogK) = N3.frac (57398086499270844938532582341107832076104761) (54168008861528319123115818862828608800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54168008861528319123115818862828608800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1165076303236 : Int)-1) * 54168008861528319123115818862828608800000000 < (57398086499270844938532582341107832076104761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50801099241715199229988229038421812613441535 rfl
  have hInt18 : (57398086499270844938532582341107832076104761 : Int) * 1099511627776 ≤ (1165076303236 : Int) * 54168008861528319123115818862828608800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3366909619813119893127589824406796186558464 rfl
  have hBridge19 : (rup (q11EdgeS003G032082F03LogArgument / pow2z q11EdgeS003G032082F03LogK)) = N3.frac (1165076303236) 1099511627776 := root129_rup_cert (1165076303236 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082F03LogUp = N3.frac (291269075809) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1165076303236 : Int) * 274877906944 = (291269075809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082F03LogArgument / pow2z q11EdgeS003G032082F03LogK)) = q11EdgeS003G032082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082F03LogY_exact : logCoordinate q11EdgeS003G032082F03LogDown = q11EdgeS003G032082F03LogY := by
  have hBridge1 : q11EdgeS003G032082F03LogDown = N3.frac (1165076303235) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1165076303235 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (65564675459 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082F03LogDown - (1 : Rat)) = N3.frac (65564675459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1165076303235 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2264587931011 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082F03LogDown + (1 : Rat)) = N3.frac (2264587931011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65564675459 : Int) * 1099511627776 * (2264587931011 : Int) = (65564675459 : Int) * 1099511627776 * (2264587931011 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082F03LogDown - (1 : Rat)) / (q11EdgeS003G032082F03LogDown + (1 : Rat))) = N3.frac (65564675459) (2264587931011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082F03LogDown = ((q11EdgeS003G032082F03LogDown - (1 : Rat)) / (q11EdgeS003G032082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082F03LogDown = N3.frac (65564675459) (2264587931011) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt23 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65564675459 : Int) * 2264587931011 = (65564675459 : Int) * 2264587931011 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082F03LogDown = q11EdgeS003G032082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082F03LogH0 : Rat := ((1756379959630773377763812834044697586042380205444957849589827299650914764468111071618100524549707188034502874061494670738327124 : Rat) / 1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495)
def q11EdgeS003G032082F03LogH1 : Rat := ((114186812509085140342081382003659872377268185511953658651083378768124860553918820608384806363595473509 : Rat) / 342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095)
def q11EdgeS003G032082F03LogH2 : Rat := ((13360737871614036110856938035711221496798387494044100009217104093604011377824 : Rat) / 66763689634456480837504919128957102887591670558604760482923658394373480492695)
def q11EdgeS003G032082F03LogH3 : Rat := ((372200669663887783195585351430887895273253802025897 : Rat) / 2603706026786466200778463584106256218314080435205459)
def q11EdgeS003G032082F03LogH4 : Rat := ((56450632010099894622049460 : Rat) / 507707491230787487852729979)
def q11EdgeS003G032082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082F03LogP1 : Rat := ((4298726668043996860681 : Rat) / 5128358497280681695482121)
def q11EdgeS003G032082F03LogP2 : Rat := ((18479050966552643180637326405565783323783761 : Rat) / 26300060876630971725034985698042992104182630658641)
def q11EdgeS003G032082F03LogP3 : Rat := ((79436389190064043497386531288697021568912932347915495246487201241 : Rat) / 134876140675669658257585695210014349267861960724454061581663956352269657561)
def q11EdgeS003G032082F03LogP4 : Rat := ((341475324624450176158324412505960332795171872302051307951632181560490210135649887305121 : Rat) / 691693202114495076935307839494433718407871296791507094644021680278609560401409118698803645467966881)
def q11EdgeS003G032082F03LogP5 : Rat := ((1467909084442104899372588125281468098512186219952420080771084987147558910041715053019120897869984759174847401 : Rat) / 3547250710575154815388808558541991434723525226615904141931261364718652285244219764826567170665347662889251781719604955634601)
def q11EdgeS003G032082F03LogP6 : Rat := ((6310139927555323624466974596195655205323989752532968532849351686288120930930075315824674466675790671591155546610198965621231940081 : Rat) / 18191573323563031298334055668209090790557752097336026931092830003978789795569948333041159931981135562168839395426517213666671757487054270144204468721)
theorem q11EdgeS003G032082F03LogH6_exact : hsum (q11EdgeS003G032082F03LogY ^ 2) 6 0 = q11EdgeS003G032082F03LogH6 := by
  have hBridge1 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt2 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge6 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge8 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082F03LogH5_exact : hsum (q11EdgeS003G032082F03LogY ^ 2) 5 1 = q11EdgeS003G032082F03LogH5 := by
  have hBridge1 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt2 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge6 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge8 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4298726668043996860681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5128358497280681695482121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH6)) = q11EdgeS003G032082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F03LogY ^ 2) 5 0 q11EdgeS003G032082F03LogH6 q11EdgeS003G032082F03LogH5 q11EdgeS003G032082F03LogH6_exact hBridge32
theorem q11EdgeS003G032082F03LogH4_exact : hsum (q11EdgeS003G032082F03LogY ^ 2) 4 2 = q11EdgeS003G032082F03LogH4 := by
  have hBridge1 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt2 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge6 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge8 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F03LogH4 = N3.frac (56450632010099894622049460) (507707491230787487852729979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56411943470087498650303331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4298726668043996860681 : Int) * (1 : Int) * (56411943470087498650303331 : Int) = (4298726668043996860681 : Int) * 5128358497280681695482121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH5) = N3.frac (4298726668043996860681) (56411943470087498650303331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56411943470087498650303331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (507707491230787487852729979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56411943470087498650303331 + (4298726668043996860681 : Int) * 9) * (507707491230787487852729979 : Int) = (56450632010099894622049460 : Int) * 9 * 56411943470087498650303331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH5)) = N3.frac (56450632010099894622049460) (507707491230787487852729979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (507707491230787487852729979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507707491230787487852729979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56450632010099894622049460 : Int) * 507707491230787487852729979 = (56450632010099894622049460 : Int) * 507707491230787487852729979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH5)) = q11EdgeS003G032082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F03LogY ^ 2) 4 1 q11EdgeS003G032082F03LogH5 q11EdgeS003G032082F03LogH4 q11EdgeS003G032082F03LogH5_exact hBridge32
theorem q11EdgeS003G032082F03LogH3_exact : hsum (q11EdgeS003G032082F03LogY ^ 2) 3 3 = q11EdgeS003G032082F03LogH3 := by
  have hBridge1 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt2 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge6 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge8 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F03LogH3 = N3.frac (372200669663887783195585351430887895273253802025897) (2603706026786466200778463584106256218314080435205459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F03LogH4 = N3.frac (56450632010099894622049460) (507707491230787487852729979) := rfl
  have hInt19 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (507707491230787487852729979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2603706026786466200778463584106256218314080435205459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4298726668043996860681 : Int) * (56450632010099894622049460 : Int) * (2603706026786466200778463584106256218314080435205459 : Int) = (242665837249754512947696558565578371242311282260 : Int) * 5128358497280681695482121 * 507707491230787487852729979 := rfl
  have hBridge23 : ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH4) = N3.frac (242665837249754512947696558565578371242311282260) (2603706026786466200778463584106256218314080435205459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2603706026786466200778463584106256218314080435205459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2603706026786466200778463584106256218314080435205459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2603706026786466200778463584106256218314080435205459 + (242665837249754512947696558565578371242311282260 : Int) * 7) * (2603706026786466200778463584106256218314080435205459 : Int) = (372200669663887783195585351430887895273253802025897 : Int) * 7 * 2603706026786466200778463584106256218314080435205459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH4)) = N3.frac (372200669663887783195585351430887895273253802025897) (2603706026786466200778463584106256218314080435205459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2603706026786466200778463584106256218314080435205459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2603706026786466200778463584106256218314080435205459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (372200669663887783195585351430887895273253802025897 : Int) * 2603706026786466200778463584106256218314080435205459 = (372200669663887783195585351430887895273253802025897 : Int) * 2603706026786466200778463584106256218314080435205459 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH4)) = q11EdgeS003G032082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F03LogY ^ 2) 3 2 q11EdgeS003G032082F03LogH4 q11EdgeS003G032082F03LogH3 q11EdgeS003G032082F03LogH4_exact hBridge32
theorem q11EdgeS003G032082F03LogH2_exact : hsum (q11EdgeS003G032082F03LogY ^ 2) 2 4 = q11EdgeS003G032082F03LogH2 := by
  have hBridge1 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt2 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge6 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge8 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F03LogH2 = N3.frac (13360737871614036110856938035711221496798387494044100009217104093604011377824) (66763689634456480837504919128957102887591670558604760482923658394373480492695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F03LogH3 = N3.frac (372200669663887783195585351430887895273253802025897) (2603706026786466200778463584106256218314080435205459) := rfl
  have hInt19 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2603706026786466200778463584106256218314080435205459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13352737926891296167500983825791420577518334111720952096584731678874696098539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4298726668043996860681 : Int) * (372200669663887783195585351430887895273253802025897 : Int) * (13352737926891296167500983825791420577518334111720952096584731678874696098539 : Int) = (1599988944547988671190841983960183856010676464629582526474482945863055857 : Int) * 5128358497280681695482121 * 2603706026786466200778463584106256218314080435205459 := rfl
  have hBridge23 : ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH3) = N3.frac (1599988944547988671190841983960183856010676464629582526474482945863055857) (13352737926891296167500983825791420577518334111720952096584731678874696098539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13352737926891296167500983825791420577518334111720952096584731678874696098539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66763689634456480837504919128957102887591670558604760482923658394373480492695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13352737926891296167500983825791420577518334111720952096584731678874696098539 + (1599988944547988671190841983960183856010676464629582526474482945863055857 : Int) * 5) * (66763689634456480837504919128957102887591670558604760482923658394373480492695 : Int) = (13360737871614036110856938035711221496798387494044100009217104093604011377824 : Int) * 5 * 13352737926891296167500983825791420577518334111720952096584731678874696098539 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH3)) = N3.frac (13360737871614036110856938035711221496798387494044100009217104093604011377824) (66763689634456480837504919128957102887591670558604760482923658394373480492695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66763689634456480837504919128957102887591670558604760482923658394373480492695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66763689634456480837504919128957102887591670558604760482923658394373480492695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13360737871614036110856938035711221496798387494044100009217104093604011377824 : Int) * 66763689634456480837504919128957102887591670558604760482923658394373480492695 = (13360737871614036110856938035711221496798387494044100009217104093604011377824 : Int) * 66763689634456480837504919128957102887591670558604760482923658394373480492695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH3)) = q11EdgeS003G032082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F03LogY ^ 2) 2 3 q11EdgeS003G032082F03LogH3 q11EdgeS003G032082F03LogH2 q11EdgeS003G032082F03LogH3_exact hBridge32
theorem q11EdgeS003G032082F03LogH1_exact : hsum (q11EdgeS003G032082F03LogY ^ 2) 1 5 = q11EdgeS003G032082F03LogH1 := by
  have hBridge1 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt2 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge6 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge8 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F03LogH1 = N3.frac (114186812509085140342081382003659872377268185511953658651083378768124860553918820608384806363595473509) (342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F03LogH2 = N3.frac (13360737871614036110856938035711221496798387494044100009217104093604011377824) (66763689634456480837504919128957102887591670558604760482923658394373480492695) := rfl
  have hInt19 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66763689634456480837504919128957102887591670558604760482923658394373480492695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4298726668043996860681 : Int) * (13360737871614036110856938035711221496798387494044100009217104093604011377824 : Int) * (342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095 : Int) = (57434160193452647755588487078308839969421541354988034819801522154283087686316023082204861380938144 : Int) * 5128358497280681695482121 * 66763689634456480837504919128957102887591670558604760482923658394373480492695 := rfl
  have hBridge23 : ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH2) = N3.frac (57434160193452647755588487078308839969421541354988034819801522154283087686316023082204861380938144) (342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095 + (57434160193452647755588487078308839969421541354988034819801522154283087686316023082204861380938144 : Int) * 3) * (342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095 : Int) = (114186812509085140342081382003659872377268185511953658651083378768124860553918820608384806363595473509 : Int) * 3 * 342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH2)) = N3.frac (114186812509085140342081382003659872377268185511953658651083378768124860553918820608384806363595473509) (342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114186812509085140342081382003659872377268185511953658651083378768124860553918820608384806363595473509 : Int) * 342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095 = (114186812509085140342081382003659872377268185511953658651083378768124860553918820608384806363595473509 : Int) * 342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH2)) = q11EdgeS003G032082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F03LogY ^ 2) 1 4 q11EdgeS003G032082F03LogH2 q11EdgeS003G032082F03LogH1 q11EdgeS003G032082F03LogH2_exact hBridge32
theorem q11EdgeS003G032082F03LogH0_exact : hsum (q11EdgeS003G032082F03LogY ^ 2) 0 6 = q11EdgeS003G032082F03LogH0 := by
  have hBridge1 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt2 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge6 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge8 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F03LogH0 = N3.frac (1756379959630773377763812834044697586042380205444957849589827299650914764468111071618100524549707188034502874061494670738327124) (1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F03LogH1 = N3.frac (114186812509085140342081382003659872377268185511953658651083378768124860553918820608384806363595473509) (342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095) := rfl
  have hInt19 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4298726668043996860681 : Int) * (114186812509085140342081382003659872377268185511953658651083378768124860553918820608384806363595473509 : Int) * (1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495 : Int) = (490857896071744146352597566411825854235218270085299333852924115181883272222288028949775070360094904323242110290217699199629 : Int) * 5128358497280681695482121 * 342388135046675063082977380549744690611896291911796011848790731737911732398697513755907804506643606095 := rfl
  have hBridge23 : ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH1) = N3.frac (490857896071744146352597566411825854235218270085299333852924115181883272222288028949775070360094904323242110290217699199629) (1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495 + (490857896071744146352597566411825854235218270085299333852924115181883272222288028949775070360094904323242110290217699199629 : Int) * 1) * (1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495 : Int) = (1756379959630773377763812834044697586042380205444957849589827299650914764468111071618100524549707188034502874061494670738327124 : Int) * 1 * 1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH1)) = N3.frac (1756379959630773377763812834044697586042380205444957849589827299650914764468111071618100524549707188034502874061494670738327124) (1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1756379959630773377763812834044697586042380205444957849589827299650914764468111071618100524549707188034502874061494670738327124 : Int) * 1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495 = (1756379959630773377763812834044697586042380205444957849589827299650914764468111071618100524549707188034502874061494670738327124 : Int) * 1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082F03LogY ^ 2) * q11EdgeS003G032082F03LogH1)) = q11EdgeS003G032082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F03LogY ^ 2) 0 5 q11EdgeS003G032082F03LogH1 q11EdgeS003G032082F03LogH0 q11EdgeS003G032082F03LogH1_exact hBridge32
theorem q11EdgeS003G032082F03LogP0_exact : (q11EdgeS003G032082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082F03LogP0 := by
  have hBridge1 : q11EdgeS003G032082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082F03LogP1_exact : (q11EdgeS003G032082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082F03LogP1 := by
  have hBridge1 : q11EdgeS003G032082F03LogP1 = N3.frac (4298726668043996860681) (5128358497280681695482121) := rfl
  have hBridge2 : q11EdgeS003G032082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt4 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge8 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge10 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4298726668043996860681 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 1 * 5128358497280681695482121 := rfl
  have hBridge15 : (q11EdgeS003G032082F03LogP0 * (q11EdgeS003G032082F03LogY ^ 2)) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4298726668043996860681 : Int) * 5128358497280681695482121 = (4298726668043996860681 : Int) * 5128358497280681695482121 := rfl
  have hBridge19 : (q11EdgeS003G032082F03LogP0 * (q11EdgeS003G032082F03LogY ^ 2)) = q11EdgeS003G032082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F03LogY ^ 2) 0 q11EdgeS003G032082F03LogP0 q11EdgeS003G032082F03LogP1 q11EdgeS003G032082F03LogP0_exact hBridge19
theorem q11EdgeS003G032082F03LogP2_exact : (q11EdgeS003G032082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082F03LogP2 := by
  have hBridge1 : q11EdgeS003G032082F03LogP2 = N3.frac (18479050966552643180637326405565783323783761) (26300060876630971725034985698042992104182630658641) := rfl
  have hBridge2 : q11EdgeS003G032082F03LogP1 = N3.frac (4298726668043996860681) (5128358497280681695482121) := rfl
  have hBridge3 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt4 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge8 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge10 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge9.trans hBridge8
  have hInt11 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26300060876630971725034985698042992104182630658641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4298726668043996860681 : Int) * (4298726668043996860681 : Int) * (26300060876630971725034985698042992104182630658641 : Int) = (18479050966552643180637326405565783323783761 : Int) * 5128358497280681695482121 * 5128358497280681695482121 := rfl
  have hBridge15 : (q11EdgeS003G032082F03LogP1 * (q11EdgeS003G032082F03LogY ^ 2)) = N3.frac (18479050966552643180637326405565783323783761) (26300060876630971725034985698042992104182630658641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26300060876630971725034985698042992104182630658641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26300060876630971725034985698042992104182630658641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18479050966552643180637326405565783323783761 : Int) * 26300060876630971725034985698042992104182630658641 = (18479050966552643180637326405565783323783761 : Int) * 26300060876630971725034985698042992104182630658641 := rfl
  have hBridge19 : (q11EdgeS003G032082F03LogP1 * (q11EdgeS003G032082F03LogY ^ 2)) = q11EdgeS003G032082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F03LogY ^ 2) 1 q11EdgeS003G032082F03LogP1 q11EdgeS003G032082F03LogP2 q11EdgeS003G032082F03LogP1_exact hBridge19
theorem q11EdgeS003G032082F03LogP3_exact : (q11EdgeS003G032082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082F03LogP3 := by
  have hBridge1 : q11EdgeS003G032082F03LogP3 = N3.frac (79436389190064043497386531288697021568912932347915495246487201241) (134876140675669658257585695210014349267861960724454061581663956352269657561) := rfl
  have hBridge2 : q11EdgeS003G032082F03LogP2 = N3.frac (18479050966552643180637326405565783323783761) (26300060876630971725034985698042992104182630658641) := rfl
  have hBridge3 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt4 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge8 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge10 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge9.trans hBridge8
  have hInt11 : (26300060876630971725034985698042992104182630658641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (134876140675669658257585695210014349267861960724454061581663956352269657561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18479050966552643180637326405565783323783761 : Int) * (4298726668043996860681 : Int) * (134876140675669658257585695210014349267861960724454061581663956352269657561 : Int) = (79436389190064043497386531288697021568912932347915495246487201241 : Int) * 26300060876630971725034985698042992104182630658641 * 5128358497280681695482121 := rfl
  have hBridge15 : (q11EdgeS003G032082F03LogP2 * (q11EdgeS003G032082F03LogY ^ 2)) = N3.frac (79436389190064043497386531288697021568912932347915495246487201241) (134876140675669658257585695210014349267861960724454061581663956352269657561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (134876140675669658257585695210014349267861960724454061581663956352269657561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (134876140675669658257585695210014349267861960724454061581663956352269657561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79436389190064043497386531288697021568912932347915495246487201241 : Int) * 134876140675669658257585695210014349267861960724454061581663956352269657561 = (79436389190064043497386531288697021568912932347915495246487201241 : Int) * 134876140675669658257585695210014349267861960724454061581663956352269657561 := rfl
  have hBridge19 : (q11EdgeS003G032082F03LogP2 * (q11EdgeS003G032082F03LogY ^ 2)) = q11EdgeS003G032082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F03LogY ^ 2) 2 q11EdgeS003G032082F03LogP2 q11EdgeS003G032082F03LogP3 q11EdgeS003G032082F03LogP2_exact hBridge19
theorem q11EdgeS003G032082F03LogP4_exact : (q11EdgeS003G032082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082F03LogP4 := by
  have hBridge1 : q11EdgeS003G032082F03LogP4 = N3.frac (341475324624450176158324412505960332795171872302051307951632181560490210135649887305121) (691693202114495076935307839494433718407871296791507094644021680278609560401409118698803645467966881) := rfl
  have hBridge2 : q11EdgeS003G032082F03LogP3 = N3.frac (79436389190064043497386531288697021568912932347915495246487201241) (134876140675669658257585695210014349267861960724454061581663956352269657561) := rfl
  have hBridge3 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt4 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge8 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge10 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge9.trans hBridge8
  have hInt11 : (134876140675669658257585695210014349267861960724454061581663956352269657561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (691693202114495076935307839494433718407871296791507094644021680278609560401409118698803645467966881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79436389190064043497386531288697021568912932347915495246487201241 : Int) * (4298726668043996860681 : Int) * (691693202114495076935307839494433718407871296791507094644021680278609560401409118698803645467966881 : Int) = (341475324624450176158324412505960332795171872302051307951632181560490210135649887305121 : Int) * 134876140675669658257585695210014349267861960724454061581663956352269657561 * 5128358497280681695482121 := rfl
  have hBridge15 : (q11EdgeS003G032082F03LogP3 * (q11EdgeS003G032082F03LogY ^ 2)) = N3.frac (341475324624450176158324412505960332795171872302051307951632181560490210135649887305121) (691693202114495076935307839494433718407871296791507094644021680278609560401409118698803645467966881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (691693202114495076935307839494433718407871296791507094644021680278609560401409118698803645467966881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (691693202114495076935307839494433718407871296791507094644021680278609560401409118698803645467966881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (341475324624450176158324412505960332795171872302051307951632181560490210135649887305121 : Int) * 691693202114495076935307839494433718407871296791507094644021680278609560401409118698803645467966881 = (341475324624450176158324412505960332795171872302051307951632181560490210135649887305121 : Int) * 691693202114495076935307839494433718407871296791507094644021680278609560401409118698803645467966881 := rfl
  have hBridge19 : (q11EdgeS003G032082F03LogP3 * (q11EdgeS003G032082F03LogY ^ 2)) = q11EdgeS003G032082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F03LogY ^ 2) 3 q11EdgeS003G032082F03LogP3 q11EdgeS003G032082F03LogP4 q11EdgeS003G032082F03LogP3_exact hBridge19
theorem q11EdgeS003G032082F03LogP5_exact : (q11EdgeS003G032082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082F03LogP5 := by
  have hBridge1 : q11EdgeS003G032082F03LogP5 = N3.frac (1467909084442104899372588125281468098512186219952420080771084987147558910041715053019120897869984759174847401) (3547250710575154815388808558541991434723525226615904141931261364718652285244219764826567170665347662889251781719604955634601) := rfl
  have hBridge2 : q11EdgeS003G032082F03LogP4 = N3.frac (341475324624450176158324412505960332795171872302051307951632181560490210135649887305121) (691693202114495076935307839494433718407871296791507094644021680278609560401409118698803645467966881) := rfl
  have hBridge3 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt4 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge8 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge10 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge9.trans hBridge8
  have hInt11 : (691693202114495076935307839494433718407871296791507094644021680278609560401409118698803645467966881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3547250710575154815388808558541991434723525226615904141931261364718652285244219764826567170665347662889251781719604955634601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (341475324624450176158324412505960332795171872302051307951632181560490210135649887305121 : Int) * (4298726668043996860681 : Int) * (3547250710575154815388808558541991434723525226615904141931261364718652285244219764826567170665347662889251781719604955634601 : Int) = (1467909084442104899372588125281468098512186219952420080771084987147558910041715053019120897869984759174847401 : Int) * 691693202114495076935307839494433718407871296791507094644021680278609560401409118698803645467966881 * 5128358497280681695482121 := rfl
  have hBridge15 : (q11EdgeS003G032082F03LogP4 * (q11EdgeS003G032082F03LogY ^ 2)) = N3.frac (1467909084442104899372588125281468098512186219952420080771084987147558910041715053019120897869984759174847401) (3547250710575154815388808558541991434723525226615904141931261364718652285244219764826567170665347662889251781719604955634601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3547250710575154815388808558541991434723525226615904141931261364718652285244219764826567170665347662889251781719604955634601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3547250710575154815388808558541991434723525226615904141931261364718652285244219764826567170665347662889251781719604955634601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1467909084442104899372588125281468098512186219952420080771084987147558910041715053019120897869984759174847401 : Int) * 3547250710575154815388808558541991434723525226615904141931261364718652285244219764826567170665347662889251781719604955634601 = (1467909084442104899372588125281468098512186219952420080771084987147558910041715053019120897869984759174847401 : Int) * 3547250710575154815388808558541991434723525226615904141931261364718652285244219764826567170665347662889251781719604955634601 := rfl
  have hBridge19 : (q11EdgeS003G032082F03LogP4 * (q11EdgeS003G032082F03LogY ^ 2)) = q11EdgeS003G032082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F03LogY ^ 2) 4 q11EdgeS003G032082F03LogP4 q11EdgeS003G032082F03LogP5 q11EdgeS003G032082F03LogP4_exact hBridge19
theorem q11EdgeS003G032082F03LogP6_exact : (q11EdgeS003G032082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082F03LogP6 := by
  have hBridge1 : q11EdgeS003G032082F03LogP6 = N3.frac (6310139927555323624466974596195655205323989752532968532849351686288120930930075315824674466675790671591155546610198965621231940081) (18191573323563031298334055668209090790557752097336026931092830003978789795569948333041159931981135562168839395426517213666671757487054270144204468721) := rfl
  have hBridge2 : q11EdgeS003G032082F03LogP5 = N3.frac (1467909084442104899372588125281468098512186219952420080771084987147558910041715053019120897869984759174847401) (3547250710575154815388808558541991434723525226615904141931261364718652285244219764826567170665347662889251781719604955634601) := rfl
  have hBridge3 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hInt4 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge8 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge10 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge9.trans hBridge8
  have hInt11 : (3547250710575154815388808558541991434723525226615904141931261364718652285244219764826567170665347662889251781719604955634601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18191573323563031298334055668209090790557752097336026931092830003978789795569948333041159931981135562168839395426517213666671757487054270144204468721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1467909084442104899372588125281468098512186219952420080771084987147558910041715053019120897869984759174847401 : Int) * (4298726668043996860681 : Int) * (18191573323563031298334055668209090790557752097336026931092830003978789795569948333041159931981135562168839395426517213666671757487054270144204468721 : Int) = (6310139927555323624466974596195655205323989752532968532849351686288120930930075315824674466675790671591155546610198965621231940081 : Int) * 3547250710575154815388808558541991434723525226615904141931261364718652285244219764826567170665347662889251781719604955634601 * 5128358497280681695482121 := rfl
  have hBridge15 : (q11EdgeS003G032082F03LogP5 * (q11EdgeS003G032082F03LogY ^ 2)) = N3.frac (6310139927555323624466974596195655205323989752532968532849351686288120930930075315824674466675790671591155546610198965621231940081) (18191573323563031298334055668209090790557752097336026931092830003978789795569948333041159931981135562168839395426517213666671757487054270144204468721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18191573323563031298334055668209090790557752097336026931092830003978789795569948333041159931981135562168839395426517213666671757487054270144204468721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18191573323563031298334055668209090790557752097336026931092830003978789795569948333041159931981135562168839395426517213666671757487054270144204468721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6310139927555323624466974596195655205323989752532968532849351686288120930930075315824674466675790671591155546610198965621231940081 : Int) * 18191573323563031298334055668209090790557752097336026931092830003978789795569948333041159931981135562168839395426517213666671757487054270144204468721 = (6310139927555323624466974596195655205323989752532968532849351686288120930930075315824674466675790671591155546610198965621231940081 : Int) * 18191573323563031298334055668209090790557752097336026931092830003978789795569948333041159931981135562168839395426517213666671757487054270144204468721 := rfl
  have hBridge19 : (q11EdgeS003G032082F03LogP5 * (q11EdgeS003G032082F03LogY ^ 2)) = q11EdgeS003G032082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F03LogY ^ 2) 5 q11EdgeS003G032082F03LogP5 q11EdgeS003G032082F03LogP6 q11EdgeS003G032082F03LogP5_exact hBridge19
def q11EdgeS003G032082F03LogPositive : QI := ⟨((1937150579697 : Rat) / 549755813888), ((968575289849 : Rat) / 274877906944)⟩
theorem q11EdgeS003G032082F03LogPositive_exact : logPos q11EdgeS003G032082F03LogArgument q11EdgeS003G032082F03LogK = q11EdgeS003G032082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082F03LogArgument q11EdgeS003G032082F03LogK q11EdgeS003G032082F03LogDown q11EdgeS003G032082F03LogUp q11EdgeS003G032082F03LogY q11EdgeS003G032082F03LogH0 q11EdgeS003G032082F03LogP6 q11EdgeS003G032082F03LogPositive
    q11EdgeS003G032082F03LogDown_exact q11EdgeS003G032082F03LogUp_exact q11EdgeS003G032082F03LogY_exact q11EdgeS003G032082F03LogH0_exact q11EdgeS003G032082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F03LogDown = N3.frac (1165076303235) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082F03LogUp = N3.frac (291269075809) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G032082F03LogY = N3.frac (65564675459) (2264587931011) := rfl
  have hBridge7 : q11EdgeS003G032082F03LogH0 = N3.frac (1756379959630773377763812834044697586042380205444957849589827299650914764468111071618100524549707188034502874061494670738327124) (1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495) := rfl
  have hBridge8 : q11EdgeS003G032082F03LogP6 = N3.frac (6310139927555323624466974596195655205323989752532968532849351686288120930930075315824674466675790671591155546610198965621231940081) (18191573323563031298334055668209090790557752097336026931092830003978789795569948333041159931981135562168839395426517213666671757487054270144204468721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1165076303235 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1165076303234 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2264587931011 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2264587931010 rfl
  have hInt15 : (0 : Int) * 2264587931011 ≤ (65564675459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65564675459 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G032082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65564675459 : Int) * (1756379959630773377763812834044697586042380205444957849589827299650914764468111071618100524549707188034502874061494670738327124 : Int) * (3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445 : Int) = (115156482035883177982261595618559623528669386389884406096291563169470570524823127165405466882139213896961669032244647295416481797636849916 : Int) * 2264587931011 * 1755889101734701633617460236478285760188144987174872550255974375535732881195888783589150749479347093130179631951204453039127495 := rfl
  have hBridge21 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogH0) = N3.frac (115156482035883177982261595618559623528669386389884406096291563169470570524823127165405466882139213896961669032244647295416481797636849916) (3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (115156482035883177982261595618559623528669386389884406096291563169470570524823127165405466882139213896961669032244647295416481797636849916 : Int) * (3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445 : Int) = (230312964071766355964523191237119247057338772779768812192583126338941141049646254330810933764278427793923338064489294590832963595273699832 : Int) * 1 * 3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogH0)) = N3.frac (230312964071766355964523191237119247057338772779768812192583126338941141049646254330810933764278427793923338064489294590832963595273699832) (3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18191573323563031298334055668209090790557752097336026931092830003978789795569948333041159931981135562168839395426517213666671757487054270144204468721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (41196417394642505902541756216790122001130634156813239112714487763887070481077428949049848739868713273014246370344084712782984808294075378242936666433429855406931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65564675459 : Int) * (6310139927555323624466974596195655205323989752532968532849351686288120930930075315824674466675790671591155546610198965621231940081 : Int) * (41196417394642505902541756216790122001130634156813239112714487763887070481077428949049848739868713273014246370344084712782984808294075378242936666433429855406931 : Int) = (413722276451042564705892781263165709602931397071865805054127123850035029203375343104471708351922125955093764548285442760373570471175699172179 : Int) * 2264587931011 * 18191573323563031298334055668209090790557752097336026931092830003978789795569948333041159931981135562168839395426517213666671757487054270144204468721 := rfl
  have hBridge31 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogP6) = N3.frac (413722276451042564705892781263165709602931397071865805054127123850035029203375343104471708351922125955093764548285442760373570471175699172179) (41196417394642505902541756216790122001130634156813239112714487763887070481077428949049848739868713273014246370344084712782984808294075378242936666433429855406931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2264587931011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (65564675459 : Int) * (65564675459 : Int) * (5128358497280681695482121 : Int) = (4298726668043996860681 : Int) * 2264587931011 * 2264587931011 := rfl
  have hBridge36 : (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) = N3.frac (4298726668043996860681) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G032082F03LogY ^ 2) = (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogY) := pow_two q11EdgeS003G032082F03LogY
  have hBridge38 : (q11EdgeS003G032082F03LogY ^ 2) = N3.frac (4298726668043996860681) (5128358497280681695482121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5128358497280681695482121 - (4298726668043996860681 : Int) * 1) * (5128358497280681695482121 : Int) = (5124059770612637698621440 : Int) * 1 * 5128358497280681695482121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G032082F03LogY ^ 2)) = N3.frac (5124059770612637698621440) (5128358497280681695482121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (41196417394642505902541756216790122001130634156813239112714487763887070481077428949049848739868713273014246370344084712782984808294075378242936666433429855406931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5128358497280681695482121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (41161885460461983098959718351969990444992346913532103741946200521623492257775290138793768942578544514340246125069456036364498188154735151007226585807230693539840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5124059770612637698621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (413722276451042564705892781263165709602931397071865805054127123850035029203375343104471708351922125955093764548285442760373570471175699172179 : Int) * 5128358497280681695482121 * (41161885460461983098959718351969990444992346913532103741946200521623492257775290138793768942578544514340246125069456036364498188154735151007226585807230693539840 : Int) = (413722276451042564705892781263165709602931397071865805054127123850035029203375343104471708351922125955093764548285442760373570471175699172179 : Int) * 41196417394642505902541756216790122001130634156813239112714487763887070481077428949049848739868713273014246370344084712782984808294075378242936666433429855406931 * (5124059770612637698621440 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogP6) / ((1 : Rat) - (q11EdgeS003G032082F03LogY ^ 2))) = N3.frac (413722276451042564705892781263165709602931397071865805054127123850035029203375343104471708351922125955093764548285442760373570471175699172179) (41161885460461983098959718351969990444992346913532103741946200521623492257775290138793768942578544514340246125069456036364498188154735151007226585807230693539840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (41161885460461983098959718351969990444992346913532103741946200521623492257775290138793768942578544514340246125069456036364498188154735151007226585807230693539840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20580942730230991549479859175984995222496173456766051870973100260811746128887645069396884471289272257170123062534728018182249094077367575503613292903615346769920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (413722276451042564705892781263165709602931397071865805054127123850035029203375343104471708351922125955093764548285442760373570471175699172179 : Int) * (20580942730230991549479859175984995222496173456766051870973100260811746128887645069396884471289272257170123062534728018182249094077367575503613292903615346769920 : Int) = (413722276451042564705892781263165709602931397071865805054127123850035029203375343104471708351922125955093764548285442760373570471175699172179 : Int) * 1 * 41161885460461983098959718351969990444992346913532103741946200521623492257775290138793768942578544514340246125069456036364498188154735151007226585807230693539840 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogP6) / ((1 : Rat) - (q11EdgeS003G032082F03LogY ^ 2)))) = N3.frac (413722276451042564705892781263165709602931397071865805054127123850035029203375343104471708351922125955093764548285442760373570471175699172179) (20580942730230991549479859175984995222496173456766051870973100260811746128887645069396884471289272257170123062534728018182249094077367575503613292903615346769920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G032082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G032082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G032082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G032082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((291269075809 : Int) * 1099511627776 - (1165076303235 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G032082F03LogUp - q11EdgeS003G032082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1165076303235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1165076303235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1165076303235 : Int) = (1 : Int) * 1099511627776 * (1165076303235 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G032082F03LogUp - q11EdgeS003G032082F03LogDown) / q11EdgeS003G032082F03LogDown) = N3.frac (1) (1165076303235) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20580942730230991549479859175984995222496173456766051870973100260811746128887645069396884471289272257170123062534728018182249094077367575503613292903615346769920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((230312964071766355964523191237119247057338772779768812192583126338941141049646254330810933764278427793923338064489294590832963595273699832 : Int) * 20580942730230991549479859175984995222496173456766051870973100260811746128887645069396884471289272257170123062534728018182249094077367575503613292903615346769920 - (413722276451042564705892781263165709602931397071865805054127123850035029203375343104471708351922125955093764548285442760373570471175699172179 : Int) * 3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445) * (679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360 : Int) = (39337913128356392709977903775610655575936081168084902420101794666105550936323100612612735530925829149672753102838598456719439627872730835516354797173413752638029 : Int) * 3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445 * 20580942730230991549479859175984995222496173456766051870973100260811746128887645069396884471289272257170123062534728018182249094077367575503613292903615346769920 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogP6) / ((1 : Rat) - (q11EdgeS003G032082F03LogY ^ 2))))) = N3.frac (39337913128356392709977903775610655575936081168084902420101794666105550936323100612612735530925829149672753102838598456719439627872730835516354797173413752638029) (679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G032082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12954160882904486105591494613790604445311998826470941767542120144019844479623647447397178412485999765140801640770836345672878648844778632957825444523225907200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((39337913128356392709977903775610655575936081168084902420101794666105550936323100612612735530925829149672753102838598456719439627872730835516354797173413752638029 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360) * (12954160882904486105591494613790604445311998826470941767542120144019844479623647447397178412485999765140801640770836345672878648844778632957825444523225907200000000000000000000 : Int) = (45646011610756556490883592473869723492380410782454985046934278741906292358687524996035453714156784336210887625184989402580316345764332725526000436598525487223950270033919906137 : Int) * 679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogP6) / ((1 : Rat) - (q11EdgeS003G032082F03LogY ^ 2))))) + ((q11EdgeS003G032082F03LogK : Rat) * L2.lo)) = N3.frac (45646011610756556490883592473869723492380410782454985046934278741906292358687524996035453714156784336210887625184989402580316345764332725526000436598525487223950270033919906137) (12954160882904486105591494613790604445311998826470941767542120144019844479623647447397178412485999765140801640770836345672878648844778632957825444523225907200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20580942730230991549479859175984995222496173456766051870973100260811746128887645069396884471289272257170123062534728018182249094077367575503613292903615346769920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((230312964071766355964523191237119247057338772779768812192583126338941141049646254330810933764278427793923338064489294590832963595273699832 : Int) * 20580942730230991549479859175984995222496173456766051870973100260811746128887645069396884471289272257170123062534728018182249094077367575503613292903615346769920 + (413722276451042564705892781263165709602931397071865805054127123850035029203375343104471708351922125955093764548285442760373570471175699172179 : Int) * 3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445) * (679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360 : Int) = (39337913128356392737283574021379464846525004731453839253895266872848694069895490786715047458348601794567885854065458769755628088059570057701010448271009898001843 : Int) * 3976365267982151263495166040370923938692494570596435758631794129536298060126959647827416426430014619106810624403151561217327644930693247445 * 20580942730230991549479859175984995222496173456766051870973100260811746128887645069396884471289272257170123062534728018182249094077367575503613292903615346769920 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogP6) / ((1 : Rat) - (q11EdgeS003G032082F03LogY ^ 2))))) = N3.frac (39337913128356392737283574021379464846525004731453839253895266872848694069895490786715047458348601794567885854065458769755628088059570057701010448271009898001843) (679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1165076303235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((39337913128356392737283574021379464846525004731453839253895266872848694069895490786715047458348601794567885854065458769755628088059570057701010448271009898001843 : Int) * 1165076303235 + (1 : Int) * 679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360) * (679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360 : Int) = (39337913128939334050407708100131441526545755546207555245152670769936301724027994264070688061495880506160508030385139567201665437598036675164273259897994365072819 : Int) * 679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360 * 1165076303235 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogP6) / ((1 : Rat) - (q11EdgeS003G032082F03LogY ^ 2))))) + ((q11EdgeS003G032082F03LogUp - q11EdgeS003G032082F03LogDown) / q11EdgeS003G032082F03LogDown)) = N3.frac (39337913128939334050407708100131441526545755546207555245152670769936301724027994264070688061495880506160508030385139567201665437598036675164273259897994365072819) (679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G032082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12954160882904486105591494613790604445311998826470941767542120144019844479623647447397178412485999765140801640770836345672878648844778632957825444523225907200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((39337913128939334050407708100131441526545755546207555245152670769936301724027994264070688061495880506160508030385139567201665437598036675164273259897994365072819 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360) * (12954160882904486105591494613790604445311998826470941767542120144019844479623647447397178412485999765140801640770836345672878648844778632957825444523225907200000000000000000000 : Int) = (45646011610767675214635150012379262134429701461283418599423802528912616160613478960163793303120035694108421821376953953226436343075801535848723626205141436137388803689641504423 : Int) * 679171110097622721132835352807504842342373724073279711742112308606787622253292287290097187552545984486614061063646024600014220104553129991619238665819306443407360 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogP6) / ((1 : Rat) - (q11EdgeS003G032082F03LogY ^ 2))))) + ((q11EdgeS003G032082F03LogUp - q11EdgeS003G032082F03LogDown) / q11EdgeS003G032082F03LogDown)) + ((q11EdgeS003G032082F03LogK : Rat) * L2.hi)) = N3.frac (45646011610767675214635150012379262134429701461283418599423802528912616160613478960163793303120035694108421821376953953226436343075801535848723626205141436137388803689641504423) (12954160882904486105591494613790604445311998826470941767542120144019844479623647447397178412485999765140801640770836345672878648844778632957825444523225907200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12954160882904486105591494613790604445311998826470941767542120144019844479623647447397178412485999765140801640770836345672878648844778632957825444523225907200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3874301159394 : Int) * 12954160882904486105591494613790604445311998826470941767542120144019844479623647447397178412485999765140801640770836345672878648844778632957825444523225907200000000000000000000 ≤ (45646011610756556490883592473869723492380410782454985046934278741906292358687524996035453714156784336210887625184989402580316345764332725526000436598525487223950270033919906137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11883945099025777120877359253885670976685322960952866300975173408003149105632708760453704902793210287933917248925495627567461513777866633923883233091600621070030730702002061312 rfl
  have hInt114 : (45646011610756556490883592473869723492380410782454985046934278741906292358687524996035453714156784336210887625184989402580316345764332725526000436598525487223950270033919906137 : Int) * 1099511627776 < ((3874301159394 : Int)+1) * 12954160882904486105591494613790604445311998826470941767542120144019844479623647447397178412485999765140801640770836345672878648844778632957825444523225907200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070215783878708984714135359904933468626675865518075466566946736016695373990938686943473509692789477206884391845340718105417135066911999033942211431625286129969269297997938687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogP6) / ((1 : Rat) - (q11EdgeS003G032082F03LogY ^ 2))))) + ((q11EdgeS003G032082F03LogK : Rat) * L2.lo))) = N3.frac (3874301159394) 1099511627776 := root129_rdn_cert (3874301159394 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12954160882904486105591494613790604445311998826470941767542120144019844479623647447397178412485999765140801640770836345672878648844778632957825444523225907200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3874301159396 : Int)-1) * 12954160882904486105591494613790604445311998826470941767542120144019844479623647447397178412485999765140801640770836345672878648844778632957825444523225907200000000000000000000 < (45646011610767675214635150012379262134429701461283418599423802528912616160613478960163793303120035694108421821376953953226436343075801535848723626205141436137388803689641504423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11154950266987993597232501862483261236208320064492560771828054725321951546399635746143791257667387594443799260358450064452398176324654086399044877266035374995045238022233653247 rfl
  have hInt118 : (45646011610767675214635150012379262134429701461283418599423802528912616160613478960163793303120035694108421821376953953226436343075801535848723626205141436137388803689641504423 : Int) * 1099511627776 ≤ (3874301159396 : Int) * 12954160882904486105591494613790604445311998826470941767542120144019844479623647447397178412485999765140801640770836345672878648844778632957825444523225907200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1799210615916492508358992751307343209103678761978380995714065418697892933224011701253387154818612170697002380412386281220480472520124546558780567257190532204954761977766346752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogP6) / ((1 : Rat) - (q11EdgeS003G032082F03LogY ^ 2))))) + ((q11EdgeS003G032082F03LogUp - q11EdgeS003G032082F03LogDown) / q11EdgeS003G032082F03LogDown)) + ((q11EdgeS003G032082F03LogK : Rat) * L2.hi))) = N3.frac (3874301159396) 1099511627776 := root129_rup_cert (3874301159396 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G032082F03LogPositive.lo = N3.frac (1937150579697) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G032082F03LogPositive.hi = N3.frac (968575289849) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3874301159394 : Int) * 549755813888 = (1937150579697 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogP6) / ((1 : Rat) - (q11EdgeS003G032082F03LogY ^ 2))))) + ((q11EdgeS003G032082F03LogK : Rat) * L2.lo))) = q11EdgeS003G032082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3874301159396 : Int) * 274877906944 = (968575289849 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082F03LogY * q11EdgeS003G032082F03LogP6) / ((1 : Rat) - (q11EdgeS003G032082F03LogY ^ 2))))) + ((q11EdgeS003G032082F03LogUp - q11EdgeS003G032082F03LogDown) / q11EdgeS003G032082F03LogDown)) + ((q11EdgeS003G032082F03LogK : Rat) * L2.hi))) = q11EdgeS003G032082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G032082F03LogValue : QI := ⟨((1937150579697 : Rat) / 549755813888), ((968575289849 : Rat) / 274877906944)⟩
theorem q11EdgeS003G032082F03LogValue_exact : logI q11EdgeS003G032082F03LogArgument = q11EdgeS003G032082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082F03LogArgument q11EdgeS003G032082F03LogK q11EdgeS003G032082F03LogPositive q11EdgeS003G032082F03LogValue q11EdgeS003G032082F03LogK_exact q11EdgeS003G032082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F03LogArgument = N3.frac (57398086499270844938532582341107832076104761) (1692750276922759972597369339463394025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt7 : (0 : Int) * 1692750276922759972597369339463394025000000 < (57398086499270844938532582341107832076104761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57398086499270844938532582341107832076104760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082F03LogPositive.lo = N3.frac (1937150579697) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G032082F03LogPositive.hi = N3.frac (968575289849) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G032082F03LogValue.lo = N3.frac (1937150579697) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G032082F03LogValue.hi = N3.frac (968575289849) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1937150579697 : Int) * 549755813888 = (1937150579697 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G032082F03LogPositive.lo = q11EdgeS003G032082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (968575289849 : Int) * 274877906944 = (968575289849 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G032082F03LogPositive.hi = q11EdgeS003G032082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082F03AtanMagnitude : Rat := ((7554031974024237956181 : Rat) / 578521766825000000000)
def q11EdgeS003G032082F03AtanReduced : Rat := ((578521766825000000000 : Rat) / 7554031974024237956181)
def q11EdgeS003G032082F03AtanRatio : Rat := ((578521766825000000000 : Rat) / 7554031974024237956181)
def q11EdgeS003G032082F03AtanDown : Rat := ((84205549001 : Rat) / 1099511627776)
def q11EdgeS003G032082F03AtanUp : Rat := ((42102774501 : Rat) / 549755813888)
def q11EdgeS003G032082F03AtanIndex : Nat := 0
theorem q11EdgeS003G032082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082F03AtanArgument = q11EdgeS003G032082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082F03AtanArgument = N3.frac (7554031974024237956181) (578521766825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (0 : Int) * 578521766825000000000 ≤ (7554031974024237956181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7554031974024237956181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082F03AtanMagnitude = N3.frac (7554031974024237956181) (578521766825000000000) := rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7554031974024237956181 : Int) * 578521766825000000000 = (7554031974024237956181 : Int) * 578521766825000000000 := rfl
  have hBridge11 : q11EdgeS003G032082F03AtanArgument = q11EdgeS003G032082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082F03AtanMagnitude = q11EdgeS003G032082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G032082F03AtanMagnitude = N3.frac (7554031974024237956181) (578521766825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (1 : Int) * 578521766825000000000 < (7554031974024237956181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6975510207199237956180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7554031974024237956181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7554031974024237956181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 578521766825000000000 * (7554031974024237956181 : Int) = (578521766825000000000 : Int) * 1 * (7554031974024237956181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082F03AtanMagnitude) = N3.frac (578521766825000000000) (7554031974024237956181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082F03AtanReduced = N3.frac (578521766825000000000) (7554031974024237956181) := rfl
  have hInt14 : (7554031974024237956181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7554031974024237956181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (578521766825000000000 : Int) * 7554031974024237956181 = (578521766825000000000 : Int) * 7554031974024237956181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082F03AtanMagnitude) = q11EdgeS003G032082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082F03AtanIndex_exact : atIdx q11EdgeS003G032082F03AtanReduced = q11EdgeS003G032082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G032082F03AtanReduced = N3.frac (578521766825000000000) (7554031974024237956181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7554031974024237956181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7554031974024237956180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (578521766825000000000 : Int) * 8 < (1 : Int) * 7554031974024237956181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2925857839424237956180 rfl
  have hBridge13 : q11EdgeS003G032082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G032082F03AtanIndex]
theorem q11EdgeS003G032082F03AtanRatio_exact : (q11EdgeS003G032082F03AtanReduced - (q11EdgeS003G032082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082F03AtanReduced * ((q11EdgeS003G032082F03AtanIndex : Rat) / 4)) = q11EdgeS003G032082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G032082F03AtanReduced = N3.frac (578521766825000000000) (7554031974024237956181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G032082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G032082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G032082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7554031974024237956181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7554031974024237956181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((578521766825000000000 : Int) * 1 - (0 : Int) * 7554031974024237956181) * (7554031974024237956181 : Int) = (578521766825000000000 : Int) * 7554031974024237956181 * 1 := rfl
  have hBridge16 : (q11EdgeS003G032082F03AtanReduced - ((q11EdgeS003G032082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (578521766825000000000) (7554031974024237956181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7554031974024237956181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578521766825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7554031974024237956181 * 1 := rfl
  have hBridge22 : (q11EdgeS003G032082F03AtanReduced * ((q11EdgeS003G032082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082F03AtanReduced * ((q11EdgeS003G032082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7554031974024237956181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7554031974024237956181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (578521766825000000000 : Int) * 1 * (7554031974024237956181 : Int) = (578521766825000000000 : Int) * 7554031974024237956181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082F03AtanReduced - ((q11EdgeS003G032082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082F03AtanReduced * ((q11EdgeS003G032082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (578521766825000000000) (7554031974024237956181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082F03AtanRatio = N3.frac (578521766825000000000) (7554031974024237956181) := rfl
  have hInt35 : (7554031974024237956181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7554031974024237956181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (578521766825000000000 : Int) * 7554031974024237956181 = (578521766825000000000 : Int) * 7554031974024237956181 := rfl
  have hBridge38 : ((q11EdgeS003G032082F03AtanReduced - ((q11EdgeS003G032082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082F03AtanReduced * ((q11EdgeS003G032082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082F03AtanDown_exact : rdn q11EdgeS003G032082F03AtanRatio = q11EdgeS003G032082F03AtanDown := by
  have hBridge1 : q11EdgeS003G032082F03AtanRatio = N3.frac (578521766825000000000) (7554031974024237956181) := rfl
  have hInt2 : 0 < (7554031974024237956181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84205549001 : Int) * 7554031974024237956181 ≤ (578521766825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1784536950316713674819 rfl
  have hInt4 : (578521766825000000000 : Int) * 1099511627776 < ((84205549001 : Int)+1) * 7554031974024237956181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5769495023707524281361 rfl
  have hBridge5 : (rdn q11EdgeS003G032082F03AtanRatio) = N3.frac (84205549001) 1099511627776 := root129_rdn_cert (84205549001 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84205549001 : Int) * 1099511627776 = (84205549001 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082F03AtanRatio) = q11EdgeS003G032082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082F03AtanUp_exact : rup q11EdgeS003G032082F03AtanRatio = q11EdgeS003G032082F03AtanUp := by
  have hBridge1 : q11EdgeS003G032082F03AtanRatio = N3.frac (578521766825000000000) (7554031974024237956181) := rfl
  have hInt2 : 0 < (7554031974024237956181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84205549002 : Int)-1) * 7554031974024237956181 < (578521766825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1784536950316713674818 rfl
  have hInt4 : (578521766825000000000 : Int) * 1099511627776 ≤ (84205549002 : Int) * 7554031974024237956181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5769495023707524281362 rfl
  have hBridge5 : (rup q11EdgeS003G032082F03AtanRatio) = N3.frac (84205549002) 1099511627776 := root129_rup_cert (84205549002 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082F03AtanUp = N3.frac (42102774501) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84205549002 : Int) * 549755813888 = (42102774501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082F03AtanRatio) = q11EdgeS003G032082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082F03AtanH0 : Rat := ((1275723460287682224606054072541805293212098584760802233314580997114506402917912291092872279755273100733858075709007117541379 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G032082F03AtanH1 : Rat := ((351202765229047306522503006085021481867496663088858058785108194585689759742278089143573542149061741 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G032082F03AtanH2 : Rat := ((174188382188317066323051937526338768381570949255800881346210179189620171299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G032082F03AtanH3 : Rat := ((144031787149562656696071488171922635574359217631135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G032082F03AtanH4 : Rat := ((13234368845417882612885927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G032082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082F03AtanP1 : Rat := ((7090574482559812098001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G032082F03AtanP2 : Rat := ((50276246492728347077914937206032281228196001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G032082F03AtanP3 : Rat := ((356487470460226867377412593487977328554819288132334934356248294001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G032082F03AtanP4 : Rat := ((2527700961397579420506489114224268748284834721220736195652342991228320254289976872392001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G032082F03AtanP5 : Rat := ((17922851936427581273930782877206142684767086361482727453764372842628974775523034941314086365078016335100490001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G032082F03AtanP6 : Rat := ((127083316595131123366607470653361546624805650565943676367476096051694324623285424335593286539966187164771527651382708846622932588001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G032082F03AtanH6_exact : hsum (-q11EdgeS003G032082F03AtanDown ^ 2) 6 0 = q11EdgeS003G032082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84205549001 : Int) * (84205549001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03AtanDown ^ 2) = (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) := pow_two q11EdgeS003G032082F03AtanDown
  have hBridge8 : (q11EdgeS003G032082F03AtanDown ^ 2) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F03AtanDown ^ 2)) = N3.frac (-7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082F03AtanH5_exact : hsum (-q11EdgeS003G032082F03AtanDown ^ 2) 5 1 = q11EdgeS003G032082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84205549001 : Int) * (84205549001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03AtanDown ^ 2) = (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) := pow_two q11EdgeS003G032082F03AtanDown
  have hBridge8 : (q11EdgeS003G032082F03AtanDown ^ 2) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F03AtanDown ^ 2)) = N3.frac (-7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7090574482559812098001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH6)) = q11EdgeS003G032082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F03AtanDown ^ 2) 5 0 q11EdgeS003G032082F03AtanH6 q11EdgeS003G032082F03AtanH5 q11EdgeS003G032082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7ef8832a5b224d5f : q11EdgeS003G032082F03AtanH4 = N3.frac (13234368845417882612885927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanH4_exact : hsum (-q11EdgeS003G032082F03AtanDown ^ 2) 4 2 = q11EdgeS003G032082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84205549001 : Int) * (84205549001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03AtanDown ^ 2) = (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) := pow_two q11EdgeS003G032082F03AtanDown
  have hBridge8 : (q11EdgeS003G032082F03AtanDown ^ 2) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F03AtanDown ^ 2)) = N3.frac (-7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F03AtanH4 = N3.frac (13234368845417882612885927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ef8832a5b224d5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7090574482559812098001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7090574482559812098001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH5) = N3.frac (-7090574482559812098001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7090574482559812098001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13234368845417882612885927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH5)) = N3.frac (13234368845417882612885927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13234368845417882612885927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13234368845417882612885927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH5)) = q11EdgeS003G032082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F03AtanDown ^ 2) 4 1 q11EdgeS003G032082F03AtanH5 q11EdgeS003G032082F03AtanH4 q11EdgeS003G032082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_417c845b9032c5f8 : q11EdgeS003G032082F03AtanH3 = N3.frac (144031787149562656696071488171922635574359217631135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanH3_exact : hsum (-q11EdgeS003G032082F03AtanDown ^ 2) 3 3 = q11EdgeS003G032082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84205549001 : Int) * (84205549001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03AtanDown ^ 2) = (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) := pow_two q11EdgeS003G032082F03AtanDown
  have hBridge8 : (q11EdgeS003G032082F03AtanDown ^ 2) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F03AtanDown ^ 2)) = N3.frac (-7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F03AtanH3 = N3.frac (144031787149562656696071488171922635574359217631135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_417c845b9032c5f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F03AtanH4 = N3.frac (13234368845417882612885927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ef8832a5b224d5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7090574482559812098001 : Int) * (13234368845417882612885927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-93839278028104600870472895284197624511157731927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH4) = N3.frac (-93839278028104600870472895284197624511157731927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-93839278028104600870472895284197624511157731927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144031787149562656696071488171922635574359217631135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH4)) = N3.frac (144031787149562656696071488171922635574359217631135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144031787149562656696071488171922635574359217631135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144031787149562656696071488171922635574359217631135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH4)) = q11EdgeS003G032082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F03AtanDown ^ 2) 3 2 q11EdgeS003G032082F03AtanH4 q11EdgeS003G032082F03AtanH3 q11EdgeS003G032082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_02f745994c530e15 : q11EdgeS003G032082F03AtanH2 = N3.frac (174188382188317066323051937526338768381570949255800881346210179189620171299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanH2_exact : hsum (-q11EdgeS003G032082F03AtanDown ^ 2) 2 4 = q11EdgeS003G032082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84205549001 : Int) * (84205549001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03AtanDown ^ 2) = (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) := pow_two q11EdgeS003G032082F03AtanDown
  have hBridge8 : (q11EdgeS003G032082F03AtanDown ^ 2) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F03AtanDown ^ 2)) = N3.frac (-7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F03AtanH2 = N3.frac (174188382188317066323051937526338768381570949255800881346210179189620171299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02f745994c530e15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F03AtanH3 = N3.frac (144031787149562656696071488171922635574359217631135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_417c845b9032c5f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7090574482559812098001 : Int) * (144031787149562656696071488171922635574359217631135 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-145895444948596461138903009442032937069991306977079101565766947669837305 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH3) = N3.frac (-145895444948596461138903009442032937069991306977079101565766947669837305) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-145895444948596461138903009442032937069991306977079101565766947669837305 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174188382188317066323051937526338768381570949255800881346210179189620171299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH3)) = N3.frac (174188382188317066323051937526338768381570949255800881346210179189620171299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174188382188317066323051937526338768381570949255800881346210179189620171299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174188382188317066323051937526338768381570949255800881346210179189620171299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH3)) = q11EdgeS003G032082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F03AtanDown ^ 2) 2 3 q11EdgeS003G032082F03AtanH3 q11EdgeS003G032082F03AtanH2 q11EdgeS003G032082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3472a69ac618cc46 : q11EdgeS003G032082F03AtanH1 = N3.frac (351202765229047306522503006085021481867496663088858058785108194585689759742278089143573542149061741) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanH1_exact : hsum (-q11EdgeS003G032082F03AtanDown ^ 2) 1 5 = q11EdgeS003G032082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84205549001 : Int) * (84205549001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03AtanDown ^ 2) = (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) := pow_two q11EdgeS003G032082F03AtanDown
  have hBridge8 : (q11EdgeS003G032082F03AtanDown ^ 2) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F03AtanDown ^ 2)) = N3.frac (-7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F03AtanH1 = N3.frac (351202765229047306522503006085021481867496663088858058785108194585689759742278089143573542149061741) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3472a69ac618cc46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F03AtanH2 = N3.frac (174188382188317066323051937526338768381570949255800881346210179189620171299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02f745994c530e15
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-7090574482559812098001 : Int) * (174188382188317066323051937526338768381570949255800881346210179189620171299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1235095697902857072675575432954617041949583099989648256153670704976495011527601610215202195473299 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH2) = N3.frac (-1235095697902857072675575432954617041949583099989648256153670704976495011527601610215202195473299) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1235095697902857072675575432954617041949583099989648256153670704976495011527601610215202195473299 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351202765229047306522503006085021481867496663088858058785108194585689759742278089143573542149061741 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH2)) = N3.frac (351202765229047306522503006085021481867496663088858058785108194585689759742278089143573542149061741) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351202765229047306522503006085021481867496663088858058785108194585689759742278089143573542149061741 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351202765229047306522503006085021481867496663088858058785108194585689759742278089143573542149061741 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH2)) = q11EdgeS003G032082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F03AtanDown ^ 2) 1 4 q11EdgeS003G032082F03AtanH2 q11EdgeS003G032082F03AtanH1 q11EdgeS003G032082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1938cf855a0b846b : q11EdgeS003G032082F03AtanH0 = N3.frac (1275723460287682224606054072541805293212098584760802233314580997114506402917912291092872279755273100733858075709007117541379) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanH0_exact : hsum (-q11EdgeS003G032082F03AtanDown ^ 2) 0 6 = q11EdgeS003G032082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84205549001 : Int) * (84205549001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F03AtanDown ^ 2) = (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) := pow_two q11EdgeS003G032082F03AtanDown
  have hBridge8 : (q11EdgeS003G032082F03AtanDown ^ 2) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F03AtanDown ^ 2)) = N3.frac (-7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F03AtanH0 = N3.frac (1275723460287682224606054072541805293212098584760802233314580997114506402917912291092872279755273100733858075709007117541379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1938cf855a0b846b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F03AtanH1 = N3.frac (351202765229047306522503006085021481867496663088858058785108194585689759742278089143573542149061741) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3472a69ac618cc46
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-7090574482559812098001 : Int) * (351202765229047306522503006085021481867496663088858058785108194585689759742278089143573542149061741 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2490229365337527273625917599685584581105782689663405536595384373114169980424100248802170118395125826913994417502891679741 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH1) = N3.frac (-2490229365337527273625917599685584581105782689663405536595384373114169980424100248802170118395125826913994417502891679741) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2490229365337527273625917599685584581105782689663405536595384373114169980424100248802170118395125826913994417502891679741 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275723460287682224606054072541805293212098584760802233314580997114506402917912291092872279755273100733858075709007117541379 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH1)) = N3.frac (1275723460287682224606054072541805293212098584760802233314580997114506402917912291092872279755273100733858075709007117541379) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275723460287682224606054072541805293212098584760802233314580997114506402917912291092872279755273100733858075709007117541379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275723460287682224606054072541805293212098584760802233314580997114506402917912291092872279755273100733858075709007117541379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082F03AtanDown ^ 2)) * q11EdgeS003G032082F03AtanH1)) = q11EdgeS003G032082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F03AtanDown ^ 2) 0 5 q11EdgeS003G032082F03AtanH1 q11EdgeS003G032082F03AtanH0 q11EdgeS003G032082F03AtanH1_exact hBridge33
theorem q11EdgeS003G032082F03AtanP0_exact : (q11EdgeS003G032082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G032082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2191851f068745f9 : q11EdgeS003G032082F03AtanP1 = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanP1_exact : (q11EdgeS003G032082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G032082F03AtanP1 = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2191851f068745f9
  have hBridge2 : q11EdgeS003G032082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84205549001 : Int) * (84205549001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F03AtanDown ^ 2) = (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) := pow_two q11EdgeS003G032082F03AtanDown
  have hBridge10 : (q11EdgeS003G032082F03AtanDown ^ 2) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7090574482559812098001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F03AtanP0 * (q11EdgeS003G032082F03AtanDown ^ 2)) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7090574482559812098001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7090574482559812098001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F03AtanP0 * (q11EdgeS003G032082F03AtanDown ^ 2)) = q11EdgeS003G032082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F03AtanDown ^ 2) 0 q11EdgeS003G032082F03AtanP0 q11EdgeS003G032082F03AtanP1 q11EdgeS003G032082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cf135c0d7445753e : q11EdgeS003G032082F03AtanP2 = N3.frac (50276246492728347077914937206032281228196001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanP2_exact : (q11EdgeS003G032082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G032082F03AtanP2 = N3.frac (50276246492728347077914937206032281228196001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf135c0d7445753e
  have hBridge2 : q11EdgeS003G032082F03AtanP1 = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2191851f068745f9
  have hBridge3 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84205549001 : Int) * (84205549001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F03AtanDown ^ 2) = (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) := pow_two q11EdgeS003G032082F03AtanDown
  have hBridge10 : (q11EdgeS003G032082F03AtanDown ^ 2) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7090574482559812098001 : Int) * (7090574482559812098001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (50276246492728347077914937206032281228196001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F03AtanP1 * (q11EdgeS003G032082F03AtanDown ^ 2)) = N3.frac (50276246492728347077914937206032281228196001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50276246492728347077914937206032281228196001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (50276246492728347077914937206032281228196001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F03AtanP1 * (q11EdgeS003G032082F03AtanDown ^ 2)) = q11EdgeS003G032082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F03AtanDown ^ 2) 1 q11EdgeS003G032082F03AtanP1 q11EdgeS003G032082F03AtanP2 q11EdgeS003G032082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b363c4caefab8d3d : q11EdgeS003G032082F03AtanP3 = N3.frac (356487470460226867377412593487977328554819288132334934356248294001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanP3_exact : (q11EdgeS003G032082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G032082F03AtanP3 = N3.frac (356487470460226867377412593487977328554819288132334934356248294001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b363c4caefab8d3d
  have hBridge2 : q11EdgeS003G032082F03AtanP2 = N3.frac (50276246492728347077914937206032281228196001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf135c0d7445753e
  have hBridge3 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84205549001 : Int) * (84205549001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F03AtanDown ^ 2) = (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) := pow_two q11EdgeS003G032082F03AtanDown
  have hBridge10 : (q11EdgeS003G032082F03AtanDown ^ 2) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50276246492728347077914937206032281228196001 : Int) * (7090574482559812098001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (356487470460226867377412593487977328554819288132334934356248294001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F03AtanP2 * (q11EdgeS003G032082F03AtanDown ^ 2)) = N3.frac (356487470460226867377412593487977328554819288132334934356248294001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (356487470460226867377412593487977328554819288132334934356248294001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (356487470460226867377412593487977328554819288132334934356248294001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F03AtanP2 * (q11EdgeS003G032082F03AtanDown ^ 2)) = q11EdgeS003G032082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F03AtanDown ^ 2) 2 q11EdgeS003G032082F03AtanP2 q11EdgeS003G032082F03AtanP3 q11EdgeS003G032082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_034d70b206686b43 : q11EdgeS003G032082F03AtanP4 = N3.frac (2527700961397579420506489114224268748284834721220736195652342991228320254289976872392001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanP4_exact : (q11EdgeS003G032082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G032082F03AtanP4 = N3.frac (2527700961397579420506489114224268748284834721220736195652342991228320254289976872392001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_034d70b206686b43
  have hBridge2 : q11EdgeS003G032082F03AtanP3 = N3.frac (356487470460226867377412593487977328554819288132334934356248294001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b363c4caefab8d3d
  have hBridge3 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84205549001 : Int) * (84205549001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F03AtanDown ^ 2) = (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) := pow_two q11EdgeS003G032082F03AtanDown
  have hBridge10 : (q11EdgeS003G032082F03AtanDown ^ 2) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (356487470460226867377412593487977328554819288132334934356248294001 : Int) * (7090574482559812098001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2527700961397579420506489114224268748284834721220736195652342991228320254289976872392001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F03AtanP3 * (q11EdgeS003G032082F03AtanDown ^ 2)) = N3.frac (2527700961397579420506489114224268748284834721220736195652342991228320254289976872392001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2527700961397579420506489114224268748284834721220736195652342991228320254289976872392001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2527700961397579420506489114224268748284834721220736195652342991228320254289976872392001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F03AtanP3 * (q11EdgeS003G032082F03AtanDown ^ 2)) = q11EdgeS003G032082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F03AtanDown ^ 2) 3 q11EdgeS003G032082F03AtanP3 q11EdgeS003G032082F03AtanP4 q11EdgeS003G032082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_70a0640505bdee60 : q11EdgeS003G032082F03AtanP5 = N3.frac (17922851936427581273930782877206142684767086361482727453764372842628974775523034941314086365078016335100490001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanP5_exact : (q11EdgeS003G032082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G032082F03AtanP5 = N3.frac (17922851936427581273930782877206142684767086361482727453764372842628974775523034941314086365078016335100490001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_70a0640505bdee60
  have hBridge2 : q11EdgeS003G032082F03AtanP4 = N3.frac (2527700961397579420506489114224268748284834721220736195652342991228320254289976872392001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_034d70b206686b43
  have hBridge3 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84205549001 : Int) * (84205549001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F03AtanDown ^ 2) = (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) := pow_two q11EdgeS003G032082F03AtanDown
  have hBridge10 : (q11EdgeS003G032082F03AtanDown ^ 2) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2527700961397579420506489114224268748284834721220736195652342991228320254289976872392001 : Int) * (7090574482559812098001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17922851936427581273930782877206142684767086361482727453764372842628974775523034941314086365078016335100490001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F03AtanP4 * (q11EdgeS003G032082F03AtanDown ^ 2)) = N3.frac (17922851936427581273930782877206142684767086361482727453764372842628974775523034941314086365078016335100490001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17922851936427581273930782877206142684767086361482727453764372842628974775523034941314086365078016335100490001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17922851936427581273930782877206142684767086361482727453764372842628974775523034941314086365078016335100490001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F03AtanP4 * (q11EdgeS003G032082F03AtanDown ^ 2)) = q11EdgeS003G032082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F03AtanDown ^ 2) 4 q11EdgeS003G032082F03AtanP4 q11EdgeS003G032082F03AtanP5 q11EdgeS003G032082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d5448dcf77e7f495 : q11EdgeS003G032082F03AtanP6 = N3.frac (127083316595131123366607470653361546624805650565943676367476096051694324623285424335593286539966187164771527651382708846622932588001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanP6_exact : (q11EdgeS003G032082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G032082F03AtanP6 = N3.frac (127083316595131123366607470653361546624805650565943676367476096051694324623285424335593286539966187164771527651382708846622932588001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d5448dcf77e7f495
  have hBridge2 : q11EdgeS003G032082F03AtanP5 = N3.frac (17922851936427581273930782877206142684767086361482727453764372842628974775523034941314086365078016335100490001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_70a0640505bdee60
  have hBridge3 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84205549001 : Int) * (84205549001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7090574482559812098001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F03AtanDown ^ 2) = (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanDown) := pow_two q11EdgeS003G032082F03AtanDown
  have hBridge10 : (q11EdgeS003G032082F03AtanDown ^ 2) = N3.frac (7090574482559812098001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17922851936427581273930782877206142684767086361482727453764372842628974775523034941314086365078016335100490001 : Int) * (7090574482559812098001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (127083316595131123366607470653361546624805650565943676367476096051694324623285424335593286539966187164771527651382708846622932588001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F03AtanP5 * (q11EdgeS003G032082F03AtanDown ^ 2)) = N3.frac (127083316595131123366607470653361546624805650565943676367476096051694324623285424335593286539966187164771527651382708846622932588001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127083316595131123366607470653361546624805650565943676367476096051694324623285424335593286539966187164771527651382708846622932588001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (127083316595131123366607470653361546624805650565943676367476096051694324623285424335593286539966187164771527651382708846622932588001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F03AtanP5 * (q11EdgeS003G032082F03AtanDown ^ 2)) = q11EdgeS003G032082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F03AtanDown ^ 2) 5 q11EdgeS003G032082F03AtanP5 q11EdgeS003G032082F03AtanP6 q11EdgeS003G032082F03AtanP5_exact hBridge19
def q11EdgeS003G032082F03AtanSeries : QI := ⟨((1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657 : Rat) / (6435 * 2 ^ 520)), ((1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G032082F03AtanShifted : QI := ⟨((1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657 : Rat) / (6435 * 2 ^ 520)), ((1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G032082F03AtanPositive : QI := ⟨((629552440799224563761097421774080772223484655289529564382918926499287110123373774133961268651285934252425171616114019423384275924291881264871309817076342751419992261424874901 : Rat) / (122737884521484375 * 2 ^ 520)), ((629552440799607922642875360152748137532904916982432355021023522707438356131807508787372045666846691248414204653919722412925039740737165012858606784458050027208962916487232107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G032082F03AtanValue : QI := ⟨((1643067327313 : Rat) / 1099511627776), ((1643067327315 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6c992f3b4fde7ffa : q11EdgeS003G032082F03AtanSeries.lo = N3.frac (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_086f413c19816ade : q11EdgeS003G032082F03AtanSeries.hi = N3.frac (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanSeries_exact : atser q11EdgeS003G032082F03AtanRatio = q11EdgeS003G032082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082F03AtanRatio q11EdgeS003G032082F03AtanDown q11EdgeS003G032082F03AtanUp q11EdgeS003G032082F03AtanH0 q11EdgeS003G032082F03AtanP6 q11EdgeS003G032082F03AtanSeries
    q11EdgeS003G032082F03AtanDown_exact q11EdgeS003G032082F03AtanUp_exact q11EdgeS003G032082F03AtanH0_exact q11EdgeS003G032082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F03AtanDown = N3.frac (84205549001) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082F03AtanUp = N3.frac (42102774501) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G032082F03AtanH0 = N3.frac (1275723460287682224606054072541805293212098584760802233314580997114506402917912291092872279755273100733858075709007117541379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1938cf855a0b846b
  have hBridge7 : q11EdgeS003G032082F03AtanP6 = N3.frac (127083316595131123366607470653361546624805650565943676367476096051694324623285424335593286539966187164771527651382708846622932588001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d5448dcf77e7f495
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (84205549001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84205549001 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G032082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (84205549001 : Int) * (1275723460287682224606054072541805293212098584760802233314580997114506402917912291092872279755273100733858075709007117541379 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (107422994346979703120781774126674594238572540065118484321441184800309008518832512808241032594767229371982095253894366653188356029612379 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanH0) = N3.frac (107422994346979703120781774126674594238572540065118484321441184800309008518832512808241032594767229371982095253894366653188356029612379) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (84205549001 : Int) * (127083316595131123366607470653361546624805650565943676367476096051694324623285424335593286539966187164771527651382708846622932588001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10701120442760910286667041457234305199684218370832253622167594088777129081139661664499878358147756518186306132618133135188423543409237950137001 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanP6) = N3.frac (10701120442760910286667041457234305199684218370832253622167594088777129081139661664499878358147756518186306132618133135188423543409237950137001) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10701120442760910286667041457234305199684218370832253622167594088777129081139661664499878358147756518186306132618133135188423543409237950137001 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10701120442760910286667041457234305199684218370832253622167594088777129081139661664499878358147756518186306132618133135188423543409237950137001 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanP6) / (13 : Rat)) = N3.frac (10701120442760910286667041457234305199684218370832253622167594088777129081139661664499878358147756518186306132618133135188423543409237950137001) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((107422994346979703120781774126674594238572540065118484321441184800309008518832512808241032594767229371982095253894366653188356029612379 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10701120442760910286667041457234305199684218370832253622167594088777129081139661664499878358147756518186306132618133135188423543409237950137001 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanH0) - ((q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanP6) / (13 : Rat))) = N3.frac (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((107422994346979703120781774126674594238572540065118484321441184800309008518832512808241032594767229371982095253894366653188356029612379 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10701120442760910286667041457234305199684218370832253622167594088777129081139661664499878358147756518186306132618133135188423543409237950137001 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1688263609322946780765657157471544934465987168580939892066684298388491864394725689382811375249067382596799933677988964045362093987730810207674915755447783400647 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanH0) + ((q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanP6) / (13 : Rat))) = N3.frac (1688263609322946780765657157471544934465987168580939892066684298388491864394725689382811375249067382596799933677988964045362093987730810207674915755447783400647) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42102774501 : Int) * 1099511627776 - (84205549001 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G032082F03AtanUp - q11EdgeS003G032082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1688263609322946780765657157471544934465987168580939892066684298388491864394725689382811375249067382596799933677988964045362093987730810207674915755447783400647 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanH0) + ((q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G032082F03AtanUp - q11EdgeS003G032082F03AtanDown)) = N3.frac (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G032082F03AtanSeries.lo = N3.frac (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c992f3b4fde7ffa
  have hBridge52 : q11EdgeS003G032082F03AtanSeries.hi = N3.frac (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_086f413c19816ade
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanH0) - ((q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanP6) / (13 : Rat))) = q11EdgeS003G032082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanH0) + ((q11EdgeS003G032082F03AtanDown * q11EdgeS003G032082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G032082F03AtanUp - q11EdgeS003G032082F03AtanDown)) = q11EdgeS003G032082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8afddbc0e4ac1cb7 : q11EdgeS003G032082F03AtanShifted.lo = N3.frac (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04887096d73a5b64 : q11EdgeS003G032082F03AtanShifted.hi = N3.frac (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanShifted_exact : atanS q11EdgeS003G032082F03AtanReduced = q11EdgeS003G032082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082F03AtanReduced q11EdgeS003G032082F03AtanRatio q11EdgeS003G032082F03AtanIndex q11EdgeS003G032082F03AtanSeries q11EdgeS003G032082F03AtanShifted
    q11EdgeS003G032082F03AtanIndex_exact q11EdgeS003G032082F03AtanRatio_exact q11EdgeS003G032082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F03AtanSeries.lo = N3.frac (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c992f3b4fde7ffa
  have hBridge5 : q11EdgeS003G032082F03AtanSeries.hi = N3.frac (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_086f413c19816ade
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G032082F03AtanSeries.lo) = N3.frac (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G032082F03AtanSeries.hi) = N3.frac (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G032082F03AtanShifted.lo = N3.frac (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8afddbc0e4ac1cb7
  have hBridge17 : q11EdgeS003G032082F03AtanShifted.hi = N3.frac (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04887096d73a5b64
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G032082F03AtanSeries.lo) = q11EdgeS003G032082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G032082F03AtanSeries.hi) = q11EdgeS003G032082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G032082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5c5386fc2b646bf8 : q11EdgeS003G032082F03AtanPositive.lo = N3.frac (629552440799224563761097421774080772223484655289529564382918926499287110123373774133961268651285934252425171616114019423384275924291881264871309817076342751419992261424874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_290cb54f052a3689 : q11EdgeS003G032082F03AtanPositive.hi = N3.frac (629552440799607922642875360152748137532904916982432355021023522707438356131807508787372045666846691248414204653919722412925039740737165012858606784458050027208962916487232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F03AtanPositive_exact : atanP q11EdgeS003G032082F03AtanMagnitude = q11EdgeS003G032082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082F03AtanMagnitude q11EdgeS003G032082F03AtanReduced q11EdgeS003G032082F03AtanShifted q11EdgeS003G032082F03AtanPositive
    q11EdgeS003G032082F03AtanReduced_exact q11EdgeS003G032082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F03AtanMagnitude = N3.frac (7554031974024237956181) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (1 : Int) * 578521766825000000000 < (7554031974024237956181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6975510207199237956180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082F03AtanShifted.lo = N3.frac (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8afddbc0e4ac1cb7
  have hBridge24 : q11EdgeS003G032082F03AtanShifted.hi = N3.frac (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04887096d73a5b64
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1688263609343035232686940567480485512639706193758432121114733387744270539429914956522116567014541552370013504512402450347128345606063017931171135871393760683207 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (629552440799224563761097421774080772223484655289529564382918926499287110123373774133961268651285934252425171616114019423384275924291881264871309817076342751419992261424874901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082F03AtanShifted.hi) = N3.frac (629552440799224563761097421774080772223484655289529564382918926499287110123373774133961268651285934252425171616114019423384275924291881264871309817076342751419992261424874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1688263609322936186656418824170361134094944506618792204690497174457405918476577800025021046984019527717225367399035959602290802035926973668366940609877147769657 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (629552440799607922642875360152748137532904916982432355021023522707438356131807508787372045666846691248414204653919722412925039740737165012858606784458050027208962916487232107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082F03AtanShifted.lo) = N3.frac (629552440799607922642875360152748137532904916982432355021023522707438356131807508787372045666846691248414204653919722412925039740737165012858606784458050027208962916487232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082F03AtanPositive.lo = N3.frac (629552440799224563761097421774080772223484655289529564382918926499287110123373774133961268651285934252425171616114019423384275924291881264871309817076342751419992261424874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c5386fc2b646bf8
  have hBridge46 : q11EdgeS003G032082F03AtanPositive.hi = N3.frac (629552440799607922642875360152748137532904916982432355021023522707438356131807508787372045666846691248414204653919722412925039740737165012858606784458050027208962916487232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_290cb54f052a3689
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (629552440799224563761097421774080772223484655289529564382918926499287110123373774133961268651285934252425171616114019423384275924291881264871309817076342751419992261424874901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (629552440799224563761097421774080772223484655289529564382918926499287110123373774133961268651285934252425171616114019423384275924291881264871309817076342751419992261424874901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082F03AtanShifted.hi) = q11EdgeS003G032082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (629552440799607922642875360152748137532904916982432355021023522707438356131807508787372045666846691248414204653919722412925039740737165012858606784458050027208962916487232107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (629552440799607922642875360152748137532904916982432355021023522707438356131807508787372045666846691248414204653919722412925039740737165012858606784458050027208962916487232107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082F03AtanShifted.lo) = q11EdgeS003G032082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082F03AtanValue_exact : atanI q11EdgeS003G032082F03AtanArgument = q11EdgeS003G032082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082F03AtanArgument q11EdgeS003G032082F03AtanMagnitude q11EdgeS003G032082F03AtanPositive q11EdgeS003G032082F03AtanValue
    q11EdgeS003G032082F03AtanMagnitude_exact q11EdgeS003G032082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F03AtanArgument = N3.frac (7554031974024237956181) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (0 : Int) * 578521766825000000000 ≤ (7554031974024237956181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7554031974024237956181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082F03AtanPositive.lo = N3.frac (629552440799224563761097421774080772223484655289529564382918926499287110123373774133961268651285934252425171616114019423384275924291881264871309817076342751419992261424874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c5386fc2b646bf8
  have hBridge10 : q11EdgeS003G032082F03AtanPositive.hi = N3.frac (629552440799607922642875360152748137532904916982432355021023522707438356131807508787372045666846691248414204653919722412925039740737165012858606784458050027208962916487232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_290cb54f052a3689
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1643067327313 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (629552440799224563761097421774080772223484655289529564382918926499287110123373774133961268651285934252425171616114019423384275924291881264871309817076342751419992261424874901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 326158816558716911531373099980581910638192135952562947191758505744379273901213429591584427323416712027718313561146561141799628190642324905307192098679481188587535535676850176 rfl
  have hInt13 : (629552440799224563761097421774080772223484655289529564382918926499287110123373774133961268651285934252425171616114019423384275924291881264871309817076342751419992261424874901 : Int) * 1099511627776 < ((1643067327313 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 95126554677516547139324414001130100252089695373179491214741093329593145696068185621892433558927152997600802686070419997086632726813125180656189402073210011412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G032082F03AtanPositive.lo) = N3.frac (1643067327313) 1099511627776 := root129_rdn_cert (1643067327313 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1643067327315 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (629552440799607922642875360152748137532904916982432355021023522707438356131807508787372045666846691248414204653919722412925039740737165012858606784458050027208962916487232107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 326380993448531624554652691008775740587355065662138816956832725006005067306474441138282772527754465444389838559884306529029379060897927195513154126600469603696921888300204031 rfl
  have hInt17 : (629552440799607922642875360152748137532904916982432355021023522707438356131807508787372045666846691248414204653919722412925039740737165012858606784458050027208962916487232107 : Int) * 1099511627776 ≤ (1643067327315 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 94904377787701834116044822972936270302926765663603621449666874067967352290807174075194088354589399580929277687332674609856881856557522890450227374152221596303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G032082F03AtanPositive.hi) = N3.frac (1643067327315) 1099511627776 := root129_rup_cert (1643067327315 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082F03AtanValue.lo = N3.frac (1643067327313) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G032082F03AtanValue.hi = N3.frac (1643067327315) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643067327313 : Int) * 1099511627776 = (1643067327313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082F03AtanPositive.lo) = q11EdgeS003G032082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643067327315 : Int) * 1099511627776 = (1643067327315 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082F03AtanPositive.hi) = q11EdgeS003G032082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082F03 : EV := ⟨⟨((5593989791081 : Rat) / 1099511627776), ((5593989791089 : Rat) / 1099511627776)⟩, ⟨((1937150579697 : Rat) / 1099511627776), ((968575289849 : Rat) / 549755813888)⟩, ⟨((1643067327313 : Rat) / 1099511627776), ((1643067327315 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G032082F03AtU_exact : edge q11EdgeS003G032082F03U q11EdgeS003G032082Y = q11EdgeS003G032082F03 := by
  refine q11Edge082_exact q11EdgeS003G032082F03U q11EdgeS003G032082Y q11EdgeS003G032082F03LogArgument q11EdgeS003G032082F03AtanArgument q11EdgeS003G032082F03LogValue q11EdgeS003G032082F03AtanValue q11EdgeS003G032082F03
    q11EdgeS003G032082F03LogArgument_exact q11EdgeS003G032082F03AtanArgument_exact q11EdgeS003G032082F03LogValue_exact q11EdgeS003G032082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F03U = N3.frac (7554031974024237956181) (1301057368805372845000) := rfl
  have hBridge5 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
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
  have hInt17 : 0 < (1301057368805372845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1301057368805372844999 rfl
  have hInt18 : (0 : Int) * 1301057368805372845000 ≤ (7554031974024237956181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7554031974024237956181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082F03LogValue.lo = N3.frac (1937150579697) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G032082F03LogValue.hi = N3.frac (968575289849) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1937150579697 : Int) * (1099511627776 : Int) = (1937150579697 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.lo) = N3.frac (1937150579697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (968575289849 : Int) * (549755813888 : Int) = (968575289849 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.hi) = N3.frac (968575289849) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082F03AtanValue.lo = N3.frac (1643067327313) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G032082F03AtanValue.hi = N3.frac (1643067327315) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1937150579697 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (837638951921 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.lo) - (1 : Rat)) = N3.frac (837638951921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1430527705405155061340538142720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7554031974024237956181 : Int) * (837638951921 : Int) * (1430527705405155061340538142720000 : Int) = (6327551425499385378266159963773701 : Int) * 1301057368805372845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.lo) - (1 : Rat))) = N3.frac (6327551425499385378266159963773701) (1430527705405155061340538142720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (1643067327313 : Int) * (4470399079391109566689181696 : Int) = (2970469416279835436847578125 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082F03AtanValue.lo) = N3.frac (2970469416279835436847578125) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1430527705405155061340538142720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1430527705405155061340538142720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6327551425499385378266159963773701 : Int) * 4470399079391109566689181696 + (2970469416279835436847578125 : Int) * 1430527705405155061340538142720000) * (1430527705405155061340538142720000 : Int) = (7278101638708932718057384963773701 : Int) * 1430527705405155061340538142720000 * 4470399079391109566689181696 := rfl
  have hBridge57 : ((q11EdgeS003G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F03AtanValue.lo)) = N3.frac (7278101638708932718057384963773701) (1430527705405155061340538142720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((968575289849 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (418819475961 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.hi) - (1 : Rat)) = N3.frac (418819475961) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7554031974024237956181 : Int) * (418819475961 : Int) * (715263852702577530670269071360000 : Int) = (3163775712753469705120092100864941 : Int) * 1301057368805372845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.hi) - (1 : Rat))) = N3.frac (3163775712753469705120092100864941) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (1643067327315 : Int) * (4470399079391109566689181696 : Int) = (2970469416283451197890234375 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082F03AtanValue.hi) = N3.frac (2970469416283451197890234375) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3163775712753469705120092100864941 : Int) * 4470399079391109566689181696 + (2970469416283451197890234375 : Int) * 715263852702577530670269071360000) * (715263852702577530670269071360000 : Int) = (3639050819358821896782529600864941 : Int) * 715263852702577530670269071360000 * 4470399079391109566689181696 := rfl
  have hBridge77 : ((q11EdgeS003G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F03AtanValue.hi)) = N3.frac (3639050819358821896782529600864941) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1430527705405155061340538142720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5593989791081 : Int) * 1430527705405155061340538142720000 ≤ (7278101638708932718057384963773701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065987854172705306324217129598976 rfl
  have hInt80 : (7278101638708932718057384963773701 : Int) * 1099511627776 < ((5593989791081 : Int)+1) * 1430527705405155061340538142720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364539851232449755016321013121023 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F03AtanValue.lo))) = N3.frac (5593989791081) 1099511627776 := root129_rdn_cert (5593989791081 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (715263852702577530670269071360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5593989791089 : Int)-1) * 715263852702577530670269071360000 < (3639050819358821896782529600864941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315111363729583416040692400521215 rfl
  have hInt84 : (3639050819358821896782529600864941 : Int) * 1099511627776 ≤ (5593989791089 : Int) * 715263852702577530670269071360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 400152488972994114629576670838784 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F03AtanValue.hi))) = N3.frac (5593989791089) 1099511627776 := root129_rup_cert (5593989791089 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082F03.g.lo = N3.frac (5593989791081) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5593989791081 : Int) * 1099511627776 = (5593989791081 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F03AtanValue.lo))) = q11EdgeS003G032082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082F03.g.hi = N3.frac (5593989791089) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5593989791089 : Int) * 1099511627776 = (5593989791089 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F03AtanValue.hi))) = q11EdgeS003G032082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082F03.l.lo = N3.frac (1937150579697) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1937150579697 : Int) * 1099511627776 = (1937150579697 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.lo) = q11EdgeS003G032082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082F03.l.hi = N3.frac (968575289849) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (968575289849 : Int) * 549755813888 = (968575289849 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F03LogValue.hi) = q11EdgeS003G032082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082F03.a.lo = N3.frac (1643067327313) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1643067327313 : Int) * 1099511627776 = (1643067327313 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G032082F03AtanValue.lo = q11EdgeS003G032082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082F03.a.hi = N3.frac (1643067327315) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1643067327315 : Int) * 1099511627776 = (1643067327315 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G032082F03AtanValue.hi = q11EdgeS003G032082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082F03_exact : edge (q11EdgeS003G032082X + frequencyEdge 3) q11EdgeS003G032082Y = q11EdgeS003G032082F03 := by
  rw [q11EdgeS003G032082F03U_exact]
  exact q11EdgeS003G032082F03AtU_exact

end Li2Lean.P0.Q11Data
end
