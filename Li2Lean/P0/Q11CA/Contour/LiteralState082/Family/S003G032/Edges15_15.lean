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
def q11EdgeS003G032082E2U : Rat := ((398216445594687308681 : Rat) / 1301057368805372845000)
def q11EdgeS003G032082E2LogArgument : Rat := ((493263772232386227833408913196250977959761 : Rat) / 1692750276922759972597369339463394025000000)
def q11EdgeS003G032082E2AtanArgument : Rat := ((398216445594687308681 : Rat) / 578521766825000000000)
theorem q11EdgeS003G032082E2U_exact : q11EdgeS003G032082X - 2 = q11EdgeS003G032082E2U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 1 - (2 : Int) * 1301057368805372845000) * (1301057368805372845000 : Int) = (398216445594687308681 : Int) * 1301057368805372845000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082X - (2 : Rat)) = N3.frac (398216445594687308681) (1301057368805372845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082E2U = N3.frac (398216445594687308681) (1301057368805372845000) := rfl
  have hInt9 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (398216445594687308681 : Int) * 1301057368805372845000 = (398216445594687308681 : Int) * 1301057368805372845000 := rfl
  have hBridge12 : (q11EdgeS003G032082X - (2 : Rat)) = q11EdgeS003G032082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082E2LogArgument_exact : q11EdgeS003G032082E2U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082E2LogArgument := by
  have hBridge1 : q11EdgeS003G032082E2U = N3.frac (398216445594687308681) (1301057368805372845000) := rfl
  have hInt2 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (398216445594687308681 : Int) * (398216445594687308681 : Int) * (1692750276922759972597369339463394025000000 : Int) = (158576337542066557252783913196250977959761 : Int) * 1301057368805372845000 * 1301057368805372845000 := rfl
  have hBridge6 : (q11EdgeS003G032082E2U * q11EdgeS003G032082E2U) = N3.frac (158576337542066557252783913196250977959761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2U ^ 2) = (q11EdgeS003G032082E2U * q11EdgeS003G032082E2U) := pow_two q11EdgeS003G032082E2U
  have hBridge8 : (q11EdgeS003G032082E2U ^ 2) = N3.frac (158576337542066557252783913196250977959761) (1692750276922759972597369339463394025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((158576337542066557252783913196250977959761 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 1692750276922759972597369339463394025000000) * (1692750276922759972597369339463394025000000 : Int) = (493263772232386227833408913196250977959761 : Int) * 1692750276922759972597369339463394025000000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082E2U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (493263772232386227833408913196250977959761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082E2LogArgument = N3.frac (493263772232386227833408913196250977959761) (1692750276922759972597369339463394025000000) := rfl
  have hInt23 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (493263772232386227833408913196250977959761 : Int) * 1692750276922759972597369339463394025000000 = (493263772232386227833408913196250977959761 : Int) * 1692750276922759972597369339463394025000000 := rfl
  have hBridge26 : ((q11EdgeS003G032082E2U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082E2AtanArgument_exact : q11EdgeS003G032082E2U / q11EdgeS003G032082Y = q11EdgeS003G032082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G032082E2U = N3.frac (398216445594687308681) (1301057368805372845000) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (398216445594687308681 : Int) * 260211473761074569 * (578521766825000000000 : Int) = (398216445594687308681 : Int) * 1301057368805372845000 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082E2U / q11EdgeS003G032082Y) = N3.frac (398216445594687308681) (578521766825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082E2AtanArgument = N3.frac (398216445594687308681) (578521766825000000000) := rfl
  have hInt10 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (398216445594687308681 : Int) * 578521766825000000000 = (398216445594687308681 : Int) * 578521766825000000000 := rfl
  have hBridge13 : (q11EdgeS003G032082E2U / q11EdgeS003G032082Y) = q11EdgeS003G032082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082E2LogK : Int := -2
def q11EdgeS003G032082E2LogDown : Rat := ((1281581248041 : Rat) / 1099511627776)
def q11EdgeS003G032082E2LogUp : Rat := ((640790624021 : Rat) / 549755813888)
def q11EdgeS003G032082E2LogY : Rat := ((182069620265 : Rat) / 2381092875817)
theorem q11EdgeS003G032082E2LogK_exact : logRed q11EdgeS003G032082E2LogArgument = q11EdgeS003G032082E2LogK := by
  have hBridge1 : q11EdgeS003G032082E2LogArgument = N3.frac (493263772232386227833408913196250977959761) (1692750276922759972597369339463394025000000) := rfl
  have hInt2 : (1692750276922759972597369339463394025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (830592219963643381957490070955925763281841 : Int) * 493263772232386227833408913196250977959761 + (-242032777776844663721260000772391911984552 : Int) * 1692750276922759972597369339463394025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082E2LogArgument.num = (493263772232386227833408913196250977959761 : Int) ∧ q11EdgeS003G032082E2LogArgument.den = (1692750276922759972597369339463394025000000 : Nat) := N3.canonical hInt2 (830592219963643381957490070955925763281841) (-242032777776844663721260000772391911984552) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 493263772232386227833408913196250977959761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (493263772232386227833408913196250977959761 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 493263772232386227833408913196250977959761 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1692750276922759972597369339463394025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1692750276922759972597369339463394025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1692750276922759972597369339463394025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (493263772232386227833408913196250977959761 : Int) * 4 * (423187569230689993149342334865848506250000 : Int) = (493263772232386227833408913196250977959761 : Int) * 1692750276922759972597369339463394025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G032082E2LogArgument / pow2z (-2 : Int)) = N3.frac (493263772232386227833408913196250977959761) (423187569230689993149342334865848506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (423187569230689993149342334865848506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423187569230689993149342334865848506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (493263772232386227833408913196250977959761 : Int) * 3 ≤ (4 : Int) * 423187569230689993149342334865848506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212958960225601289097142599874641091120717 rfl
  have hBridge43 : (q11EdgeS003G032082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (423187569230689993149342334865848506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423187569230689993149342334865848506249999 rfl
  have hInt46 : (2 : Int) * 423187569230689993149342334865848506250000 ≤ (493263772232386227833408913196250977959761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633416178235778697201542069857055921379283 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G032082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (138 : Int) - 140 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G032082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 493263772232386227833408913196250977959761 : Int) - (Nat.log2 1692750276922759972597369339463394025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G032082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G032082E2LogDown_exact : rdn (q11EdgeS003G032082E2LogArgument / pow2z q11EdgeS003G032082E2LogK) = q11EdgeS003G032082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G032082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G032082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G032082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G032082E2LogArgument = N3.frac (493263772232386227833408913196250977959761) (1692750276922759972597369339463394025000000) := rfl
  have hInt11 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (493263772232386227833408913196250977959761 : Int) * 4 * (423187569230689993149342334865848506250000 : Int) = (493263772232386227833408913196250977959761 : Int) * 1692750276922759972597369339463394025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082E2LogArgument / pow2z q11EdgeS003G032082E2LogK) = N3.frac (493263772232386227833408913196250977959761) (423187569230689993149342334865848506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (423187569230689993149342334865848506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1281581248041 : Int) * 423187569230689993149342334865848506250000 ≤ (493263772232386227833408913196250977959761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56319049931942287705922768858127781671536 rfl
  have hInt19 : (493263772232386227833408913196250977959761 : Int) * 1099511627776 < ((1281581248041 : Int)+1) * 423187569230689993149342334865848506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366868519298747705443419566007720724578463 rfl
  have hBridge20 : (rdn (q11EdgeS003G032082E2LogArgument / pow2z q11EdgeS003G032082E2LogK)) = N3.frac (1281581248041) 1099511627776 := root129_rdn_cert (1281581248041 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G032082E2LogDown = N3.frac (1281581248041) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1281581248041 : Int) * 1099511627776 = (1281581248041 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G032082E2LogArgument / pow2z q11EdgeS003G032082E2LogK)) = q11EdgeS003G032082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G032082E2LogUp_exact : rup (q11EdgeS003G032082E2LogArgument / pow2z q11EdgeS003G032082E2LogK) = q11EdgeS003G032082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G032082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G032082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G032082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G032082E2LogArgument = N3.frac (493263772232386227833408913196250977959761) (1692750276922759972597369339463394025000000) := rfl
  have hInt18 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (493263772232386227833408913196250977959761 : Int) * 4 * (423187569230689993149342334865848506250000 : Int) = (493263772232386227833408913196250977959761 : Int) * 1692750276922759972597369339463394025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G032082E2LogArgument / pow2z q11EdgeS003G032082E2LogK) = N3.frac (493263772232386227833408913196250977959761) (423187569230689993149342334865848506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (423187569230689993149342334865848506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1281581248042 : Int)-1) * 423187569230689993149342334865848506250000 < (493263772232386227833408913196250977959761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56319049931942287705922768858127781671535 rfl
  have hInt26 : (493263772232386227833408913196250977959761 : Int) * 1099511627776 ≤ (1281581248042 : Int) * 423187569230689993149342334865848506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 366868519298747705443419566007720724578464 rfl
  have hBridge27 : (rup (q11EdgeS003G032082E2LogArgument / pow2z q11EdgeS003G032082E2LogK)) = N3.frac (1281581248042) 1099511627776 := root129_rup_cert (1281581248042 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G032082E2LogUp = N3.frac (640790624021) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1281581248042 : Int) * 549755813888 = (640790624021 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G032082E2LogArgument / pow2z q11EdgeS003G032082E2LogK)) = q11EdgeS003G032082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G032082E2LogY_exact : logCoordinate q11EdgeS003G032082E2LogDown = q11EdgeS003G032082E2LogY := by
  have hBridge1 : q11EdgeS003G032082E2LogDown = N3.frac (1281581248041) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1281581248041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (182069620265 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082E2LogDown - (1 : Rat)) = N3.frac (182069620265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1281581248041 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2381092875817 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082E2LogDown + (1 : Rat)) = N3.frac (2381092875817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182069620265 : Int) * 1099511627776 * (2381092875817 : Int) = (182069620265 : Int) * 1099511627776 * (2381092875817 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082E2LogDown - (1 : Rat)) / (q11EdgeS003G032082E2LogDown + (1 : Rat))) = N3.frac (182069620265) (2381092875817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082E2LogDown = ((q11EdgeS003G032082E2LogDown - (1 : Rat)) / (q11EdgeS003G032082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082E2LogDown = N3.frac (182069620265) (2381092875817) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt23 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182069620265 : Int) * 2381092875817 = (182069620265 : Int) * 2381092875817 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082E2LogDown = q11EdgeS003G032082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082E2LogH0 : Rat := ((4067664844708090934272609101873822565223018228995211413255860595267459322130144111661452397479104904367760369960059562627459132 : Rat) / 4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157)
def q11EdgeS003G032082E2LogH1 : Rat := ((239524489000424903589984407836619043098506898178230073944335772967138818601008450949056801003424344711 : Rat) / 716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213)
def q11EdgeS003G032082E2LogH2 : Rat := ((126826345761811767536419728790663742112641705177431191679041519086335784048992 : Rat) / 631482402672401130623695131587716424891486147845454359578464126548916828550585)
def q11EdgeS003G032082E2LogH3 : Rat := ((3196836627584396494530598305153084415025437792643279 : Rat) / 22276070163010784839651803337845750671104947648128853)
def q11EdgeS003G032082E2LogH4 : Rat := ((62663980235542156905624404 : Rat) / 561290725043380666958331411)
def q11EdgeS003G032082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082E2LogP1 : Rat := ((33149346623441298670225 : Rat) / 5669603283266471383417489)
def q11EdgeS003G032082E2LogP2 : Rat := ((1098879181561059029296309733316692353301550625 : Rat) / 32144401389625952149569701786213204431608871065121)
def q11EdgeS003G032082E2LogP3 : Rat := ((36427126886851029922668114813754917054259060825814689554243017640625 : Rat) / 182246003657258623556621971598186558410241312509510637684982431904449301169)
def q11EdgeS003G032082E2LogP4 : Rat := ((1207535455668302934526354926493667957253565374188471468113828564999140413050674029437890625 : Rat) / 1033262540697386843613543531791685949479161449038293072134477651318201973791565697476243581022744641)
def q11EdgeS003G032082E2LogP5 : Rat := ((40029011380043707881618175310751230798944818982983028569820472118159177283931926908168061862817993012041494140625 : Rat) / 5858188693214160456725456192666474529672635589958103050857413918492348146387444829322248510452350722437919178340713140426449)
def q11EdgeS003G032082E2LogP6 : Rat := ((1326935573230745206950352623903409740763920471414251165537634534537970538386292467425442959232657187308232418813818884636154941650390625 : Rat) / 33213605849041523592940895251043355115351459562165378417423165509008624368400737959209595632595353938600292398198492619377593186014062063092464766561)
theorem q11EdgeS003G032082E2LogH6_exact : hsum (q11EdgeS003G032082E2LogY ^ 2) 6 0 = q11EdgeS003G032082E2LogH6 := by
  have hBridge1 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt2 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge6 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge8 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082E2LogH5_exact : hsum (q11EdgeS003G032082E2LogY ^ 2) 5 1 = q11EdgeS003G032082E2LogH5 := by
  have hBridge1 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt2 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge6 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge8 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33149346623441298670225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5669603283266471383417489 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH6)) = q11EdgeS003G032082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082E2LogY ^ 2) 5 0 q11EdgeS003G032082E2LogH6 q11EdgeS003G032082E2LogH5 q11EdgeS003G032082E2LogH6_exact hBridge32
theorem q11EdgeS003G032082E2LogH4_exact : hsum (q11EdgeS003G032082E2LogY ^ 2) 4 2 = q11EdgeS003G032082E2LogH4 := by
  have hBridge1 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt2 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge6 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge8 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E2LogH4 = N3.frac (62663980235542156905624404) (561290725043380666958331411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62365636115931185217592379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33149346623441298670225 : Int) * (1 : Int) * (62365636115931185217592379 : Int) = (33149346623441298670225 : Int) * 5669603283266471383417489 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH5) = N3.frac (33149346623441298670225) (62365636115931185217592379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62365636115931185217592379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (561290725043380666958331411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62365636115931185217592379 + (33149346623441298670225 : Int) * 9) * (561290725043380666958331411 : Int) = (62663980235542156905624404 : Int) * 9 * 62365636115931185217592379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH5)) = N3.frac (62663980235542156905624404) (561290725043380666958331411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (561290725043380666958331411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (561290725043380666958331411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62663980235542156905624404 : Int) * 561290725043380666958331411 = (62663980235542156905624404 : Int) * 561290725043380666958331411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH5)) = q11EdgeS003G032082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082E2LogY ^ 2) 4 1 q11EdgeS003G032082E2LogH5 q11EdgeS003G032082E2LogH4 q11EdgeS003G032082E2LogH5_exact hBridge32
theorem q11EdgeS003G032082E2LogH3_exact : hsum (q11EdgeS003G032082E2LogY ^ 2) 3 3 = q11EdgeS003G032082E2LogH3 := by
  have hBridge1 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt2 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge6 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge8 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E2LogH3 = N3.frac (3196836627584396494530598305153084415025437792643279) (22276070163010784839651803337845750671104947648128853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082E2LogH4 = N3.frac (62663980235542156905624404) (561290725043380666958331411) := rfl
  have hInt19 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (561290725043380666958331411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3182295737572969262807400476835107238729278235446979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33149346623441298670225 : Int) * (62663980235542156905624404 : Int) * (3182295737572969262807400476835107238729278235446979 : Int) = (2077270001632461674742546902568168042308508170900 : Int) * 5669603283266471383417489 * 561290725043380666958331411 := rfl
  have hBridge23 : ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH4) = N3.frac (2077270001632461674742546902568168042308508170900) (3182295737572969262807400476835107238729278235446979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3182295737572969262807400476835107238729278235446979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22276070163010784839651803337845750671104947648128853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3182295737572969262807400476835107238729278235446979 + (2077270001632461674742546902568168042308508170900 : Int) * 7) * (22276070163010784839651803337845750671104947648128853 : Int) = (3196836627584396494530598305153084415025437792643279 : Int) * 7 * 3182295737572969262807400476835107238729278235446979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH4)) = N3.frac (3196836627584396494530598305153084415025437792643279) (22276070163010784839651803337845750671104947648128853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22276070163010784839651803337845750671104947648128853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22276070163010784839651803337845750671104947648128853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3196836627584396494530598305153084415025437792643279 : Int) * 22276070163010784839651803337845750671104947648128853 = (3196836627584396494530598305153084415025437792643279 : Int) * 22276070163010784839651803337845750671104947648128853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH4)) = q11EdgeS003G032082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082E2LogY ^ 2) 3 2 q11EdgeS003G032082E2LogH4 q11EdgeS003G032082E2LogH3 q11EdgeS003G032082E2LogH4_exact hBridge32
theorem q11EdgeS003G032082E2LogH2_exact : hsum (q11EdgeS003G032082E2LogY ^ 2) 2 4 = q11EdgeS003G032082E2LogH2 := by
  have hBridge1 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt2 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge6 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge8 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E2LogH2 = N3.frac (126826345761811767536419728790663742112641705177431191679041519086335784048992) (631482402672401130623695131587716424891486147845454359578464126548916828550585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082E2LogH3 = N3.frac (3196836627584396494530598305153084415025437792643279) (22276070163010784839651803337845750671104947648128853) := rfl
  have hInt19 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22276070163010784839651803337845750671104947648128853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126296480534480226124739026317543284978297229569090871915692825309783365710117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33149346623441298670225 : Int) * (3196836627584396494530598305153084415025437792643279 : Int) * (126296480534480226124739026317543284978297229569090871915692825309783365710117 : Int) = (105973045466308282336140494624091426868895121668063952669738755310483667775 : Int) * 5669603283266471383417489 * 22276070163010784839651803337845750671104947648128853 := rfl
  have hBridge23 : ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH3) = N3.frac (105973045466308282336140494624091426868895121668063952669738755310483667775) (126296480534480226124739026317543284978297229569090871915692825309783365710117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126296480534480226124739026317543284978297229569090871915692825309783365710117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (631482402672401130623695131587716424891486147845454359578464126548916828550585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126296480534480226124739026317543284978297229569090871915692825309783365710117 + (105973045466308282336140494624091426868895121668063952669738755310483667775 : Int) * 5) * (631482402672401130623695131587716424891486147845454359578464126548916828550585 : Int) = (126826345761811767536419728790663742112641705177431191679041519086335784048992 : Int) * 5 * 126296480534480226124739026317543284978297229569090871915692825309783365710117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH3)) = N3.frac (126826345761811767536419728790663742112641705177431191679041519086335784048992) (631482402672401130623695131587716424891486147845454359578464126548916828550585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (631482402672401130623695131587716424891486147845454359578464126548916828550585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (631482402672401130623695131587716424891486147845454359578464126548916828550585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126826345761811767536419728790663742112641705177431191679041519086335784048992 : Int) * 631482402672401130623695131587716424891486147845454359578464126548916828550585 = (126826345761811767536419728790663742112641705177431191679041519086335784048992 : Int) * 631482402672401130623695131587716424891486147845454359578464126548916828550585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH3)) = q11EdgeS003G032082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082E2LogY ^ 2) 2 3 q11EdgeS003G032082E2LogH3 q11EdgeS003G032082E2LogH2 q11EdgeS003G032082E2LogH3_exact hBridge32
theorem q11EdgeS003G032082E2LogH1_exact : hsum (q11EdgeS003G032082E2LogY ^ 2) 1 5 = q11EdgeS003G032082E2LogH1 := by
  have hBridge1 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt2 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge6 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge8 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E2LogH1 = N3.frac (239524489000424903589984407836619043098506898178230073944335772967138818601008450949056801003424344711) (716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082E2LogH2 = N3.frac (126826345761811767536419728790663742112641705177431191679041519086335784048992) (631482402672401130623695131587716424891486147845454359578464126548916828550585) := rfl
  have hInt19 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (631482402672401130623695131587716424891486147845454359578464126548916828550585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33149346623441298670225 : Int) * (126826345761811767536419728790663742112641705177431191679041519086335784048992 : Int) * (716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213 : Int) = (840842099328542715255851992739588768820603450384374281271435512634162655156774832044533787170332640 : Int) * 5669603283266471383417489 * 631482402672401130623695131587716424891486147845454359578464126548916828550585 := rfl
  have hBridge23 : ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH2) = N3.frac (840842099328542715255851992739588768820603450384374281271435512634162655156774832044533787170332640) (716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213 + (840842099328542715255851992739588768820603450384374281271435512634162655156774832044533787170332640 : Int) * 3) * (716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213 : Int) = (239524489000424903589984407836619043098506898178230073944335772967138818601008450949056801003424344711 : Int) * 3 * 716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH2)) = N3.frac (239524489000424903589984407836619043098506898178230073944335772967138818601008450949056801003424344711) (716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239524489000424903589984407836619043098506898178230073944335772967138818601008450949056801003424344711 : Int) * 716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213 = (239524489000424903589984407836619043098506898178230073944335772967138818601008450949056801003424344711 : Int) * 716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH2)) = q11EdgeS003G032082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082E2LogY ^ 2) 1 4 q11EdgeS003G032082E2LogH2 q11EdgeS003G032082E2LogH1 q11EdgeS003G032082E2LogH2_exact hBridge32
theorem q11EdgeS003G032082E2LogH0_exact : hsum (q11EdgeS003G032082E2LogY ^ 2) 0 6 = q11EdgeS003G032082E2LogH0 := by
  have hBridge1 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt2 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge6 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge8 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E2LogH0 = N3.frac (4067664844708090934272609101873822565223018228995211413255860595267459322130144111661452397479104904367760369960059562627459132) (4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082E2LogH1 = N3.frac (239524489000424903589984407836619043098506898178230073944335772967138818601008450949056801003424344711) (716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213) := rfl
  have hInt19 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33149346623441298670225 : Int) * (239524489000424903589984407836619043098506898178230073944335772967138818601008450949056801003424344711 : Int) * (4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157 : Int) = (7940080310677737761867960355955716159881765154245999011672749752262056683644844941134179735625853718282379369945356311929975 : Int) * 5669603283266471383417489 * 716050940703289082624185667531638362989058884183537098989193012363513967837555028351036801648762036213 := rfl
  have hBridge23 : ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH1) = N3.frac (7940080310677737761867960355955716159881765154245999011672749752262056683644844941134179735625853718282379369945356311929975) (4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157 + (7940080310677737761867960355955716159881765154245999011672749752262056683644844941134179735625853718282379369945356311929975 : Int) * 1) * (4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157 : Int) = (4067664844708090934272609101873822565223018228995211413255860595267459322130144111661452397479104904367760369960059562627459132 : Int) * 1 * 4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH1)) = N3.frac (4067664844708090934272609101873822565223018228995211413255860595267459322130144111661452397479104904367760369960059562627459132) (4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4067664844708090934272609101873822565223018228995211413255860595267459322130144111661452397479104904367760369960059562627459132 : Int) * 4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157 = (4067664844708090934272609101873822565223018228995211413255860595267459322130144111661452397479104904367760369960059562627459132 : Int) * 4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082E2LogY ^ 2) * q11EdgeS003G032082E2LogH1)) = q11EdgeS003G032082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082E2LogY ^ 2) 0 5 q11EdgeS003G032082E2LogH1 q11EdgeS003G032082E2LogH0 q11EdgeS003G032082E2LogH1_exact hBridge32
theorem q11EdgeS003G032082E2LogP0_exact : (q11EdgeS003G032082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082E2LogP0 := by
  have hBridge1 : q11EdgeS003G032082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082E2LogP1_exact : (q11EdgeS003G032082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082E2LogP1 := by
  have hBridge1 : q11EdgeS003G032082E2LogP1 = N3.frac (33149346623441298670225) (5669603283266471383417489) := rfl
  have hBridge2 : q11EdgeS003G032082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt4 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge8 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge10 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33149346623441298670225 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 1 * 5669603283266471383417489 := rfl
  have hBridge15 : (q11EdgeS003G032082E2LogP0 * (q11EdgeS003G032082E2LogY ^ 2)) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33149346623441298670225 : Int) * 5669603283266471383417489 = (33149346623441298670225 : Int) * 5669603283266471383417489 := rfl
  have hBridge19 : (q11EdgeS003G032082E2LogP0 * (q11EdgeS003G032082E2LogY ^ 2)) = q11EdgeS003G032082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E2LogY ^ 2) 0 q11EdgeS003G032082E2LogP0 q11EdgeS003G032082E2LogP1 q11EdgeS003G032082E2LogP0_exact hBridge19
theorem q11EdgeS003G032082E2LogP2_exact : (q11EdgeS003G032082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082E2LogP2 := by
  have hBridge1 : q11EdgeS003G032082E2LogP2 = N3.frac (1098879181561059029296309733316692353301550625) (32144401389625952149569701786213204431608871065121) := rfl
  have hBridge2 : q11EdgeS003G032082E2LogP1 = N3.frac (33149346623441298670225) (5669603283266471383417489) := rfl
  have hBridge3 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt4 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge8 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge10 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge9.trans hBridge8
  have hInt11 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32144401389625952149569701786213204431608871065121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33149346623441298670225 : Int) * (33149346623441298670225 : Int) * (32144401389625952149569701786213204431608871065121 : Int) = (1098879181561059029296309733316692353301550625 : Int) * 5669603283266471383417489 * 5669603283266471383417489 := rfl
  have hBridge15 : (q11EdgeS003G032082E2LogP1 * (q11EdgeS003G032082E2LogY ^ 2)) = N3.frac (1098879181561059029296309733316692353301550625) (32144401389625952149569701786213204431608871065121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32144401389625952149569701786213204431608871065121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32144401389625952149569701786213204431608871065121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1098879181561059029296309733316692353301550625 : Int) * 32144401389625952149569701786213204431608871065121 = (1098879181561059029296309733316692353301550625 : Int) * 32144401389625952149569701786213204431608871065121 := rfl
  have hBridge19 : (q11EdgeS003G032082E2LogP1 * (q11EdgeS003G032082E2LogY ^ 2)) = q11EdgeS003G032082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E2LogY ^ 2) 1 q11EdgeS003G032082E2LogP1 q11EdgeS003G032082E2LogP2 q11EdgeS003G032082E2LogP1_exact hBridge19
theorem q11EdgeS003G032082E2LogP3_exact : (q11EdgeS003G032082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082E2LogP3 := by
  have hBridge1 : q11EdgeS003G032082E2LogP3 = N3.frac (36427126886851029922668114813754917054259060825814689554243017640625) (182246003657258623556621971598186558410241312509510637684982431904449301169) := rfl
  have hBridge2 : q11EdgeS003G032082E2LogP2 = N3.frac (1098879181561059029296309733316692353301550625) (32144401389625952149569701786213204431608871065121) := rfl
  have hBridge3 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt4 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge8 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge10 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge9.trans hBridge8
  have hInt11 : (32144401389625952149569701786213204431608871065121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182246003657258623556621971598186558410241312509510637684982431904449301169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1098879181561059029296309733316692353301550625 : Int) * (33149346623441298670225 : Int) * (182246003657258623556621971598186558410241312509510637684982431904449301169 : Int) = (36427126886851029922668114813754917054259060825814689554243017640625 : Int) * 32144401389625952149569701786213204431608871065121 * 5669603283266471383417489 := rfl
  have hBridge15 : (q11EdgeS003G032082E2LogP2 * (q11EdgeS003G032082E2LogY ^ 2)) = N3.frac (36427126886851029922668114813754917054259060825814689554243017640625) (182246003657258623556621971598186558410241312509510637684982431904449301169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182246003657258623556621971598186558410241312509510637684982431904449301169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182246003657258623556621971598186558410241312509510637684982431904449301169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36427126886851029922668114813754917054259060825814689554243017640625 : Int) * 182246003657258623556621971598186558410241312509510637684982431904449301169 = (36427126886851029922668114813754917054259060825814689554243017640625 : Int) * 182246003657258623556621971598186558410241312509510637684982431904449301169 := rfl
  have hBridge19 : (q11EdgeS003G032082E2LogP2 * (q11EdgeS003G032082E2LogY ^ 2)) = q11EdgeS003G032082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E2LogY ^ 2) 2 q11EdgeS003G032082E2LogP2 q11EdgeS003G032082E2LogP3 q11EdgeS003G032082E2LogP2_exact hBridge19
theorem q11EdgeS003G032082E2LogP4_exact : (q11EdgeS003G032082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082E2LogP4 := by
  have hBridge1 : q11EdgeS003G032082E2LogP4 = N3.frac (1207535455668302934526354926493667957253565374188471468113828564999140413050674029437890625) (1033262540697386843613543531791685949479161449038293072134477651318201973791565697476243581022744641) := rfl
  have hBridge2 : q11EdgeS003G032082E2LogP3 = N3.frac (36427126886851029922668114813754917054259060825814689554243017640625) (182246003657258623556621971598186558410241312509510637684982431904449301169) := rfl
  have hBridge3 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt4 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge8 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge10 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge9.trans hBridge8
  have hInt11 : (182246003657258623556621971598186558410241312509510637684982431904449301169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1033262540697386843613543531791685949479161449038293072134477651318201973791565697476243581022744641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36427126886851029922668114813754917054259060825814689554243017640625 : Int) * (33149346623441298670225 : Int) * (1033262540697386843613543531791685949479161449038293072134477651318201973791565697476243581022744641 : Int) = (1207535455668302934526354926493667957253565374188471468113828564999140413050674029437890625 : Int) * 182246003657258623556621971598186558410241312509510637684982431904449301169 * 5669603283266471383417489 := rfl
  have hBridge15 : (q11EdgeS003G032082E2LogP3 * (q11EdgeS003G032082E2LogY ^ 2)) = N3.frac (1207535455668302934526354926493667957253565374188471468113828564999140413050674029437890625) (1033262540697386843613543531791685949479161449038293072134477651318201973791565697476243581022744641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1033262540697386843613543531791685949479161449038293072134477651318201973791565697476243581022744641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1033262540697386843613543531791685949479161449038293072134477651318201973791565697476243581022744641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1207535455668302934526354926493667957253565374188471468113828564999140413050674029437890625 : Int) * 1033262540697386843613543531791685949479161449038293072134477651318201973791565697476243581022744641 = (1207535455668302934526354926493667957253565374188471468113828564999140413050674029437890625 : Int) * 1033262540697386843613543531791685949479161449038293072134477651318201973791565697476243581022744641 := rfl
  have hBridge19 : (q11EdgeS003G032082E2LogP3 * (q11EdgeS003G032082E2LogY ^ 2)) = q11EdgeS003G032082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E2LogY ^ 2) 3 q11EdgeS003G032082E2LogP3 q11EdgeS003G032082E2LogP4 q11EdgeS003G032082E2LogP3_exact hBridge19
theorem q11EdgeS003G032082E2LogP5_exact : (q11EdgeS003G032082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082E2LogP5 := by
  have hBridge1 : q11EdgeS003G032082E2LogP5 = N3.frac (40029011380043707881618175310751230798944818982983028569820472118159177283931926908168061862817993012041494140625) (5858188693214160456725456192666474529672635589958103050857413918492348146387444829322248510452350722437919178340713140426449) := rfl
  have hBridge2 : q11EdgeS003G032082E2LogP4 = N3.frac (1207535455668302934526354926493667957253565374188471468113828564999140413050674029437890625) (1033262540697386843613543531791685949479161449038293072134477651318201973791565697476243581022744641) := rfl
  have hBridge3 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt4 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge8 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge10 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge9.trans hBridge8
  have hInt11 : (1033262540697386843613543531791685949479161449038293072134477651318201973791565697476243581022744641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5858188693214160456725456192666474529672635589958103050857413918492348146387444829322248510452350722437919178340713140426449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1207535455668302934526354926493667957253565374188471468113828564999140413050674029437890625 : Int) * (33149346623441298670225 : Int) * (5858188693214160456725456192666474529672635589958103050857413918492348146387444829322248510452350722437919178340713140426449 : Int) = (40029011380043707881618175310751230798944818982983028569820472118159177283931926908168061862817993012041494140625 : Int) * 1033262540697386843613543531791685949479161449038293072134477651318201973791565697476243581022744641 * 5669603283266471383417489 := rfl
  have hBridge15 : (q11EdgeS003G032082E2LogP4 * (q11EdgeS003G032082E2LogY ^ 2)) = N3.frac (40029011380043707881618175310751230798944818982983028569820472118159177283931926908168061862817993012041494140625) (5858188693214160456725456192666474529672635589958103050857413918492348146387444829322248510452350722437919178340713140426449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5858188693214160456725456192666474529672635589958103050857413918492348146387444829322248510452350722437919178340713140426449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5858188693214160456725456192666474529672635589958103050857413918492348146387444829322248510452350722437919178340713140426449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40029011380043707881618175310751230798944818982983028569820472118159177283931926908168061862817993012041494140625 : Int) * 5858188693214160456725456192666474529672635589958103050857413918492348146387444829322248510452350722437919178340713140426449 = (40029011380043707881618175310751230798944818982983028569820472118159177283931926908168061862817993012041494140625 : Int) * 5858188693214160456725456192666474529672635589958103050857413918492348146387444829322248510452350722437919178340713140426449 := rfl
  have hBridge19 : (q11EdgeS003G032082E2LogP4 * (q11EdgeS003G032082E2LogY ^ 2)) = q11EdgeS003G032082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E2LogY ^ 2) 4 q11EdgeS003G032082E2LogP4 q11EdgeS003G032082E2LogP5 q11EdgeS003G032082E2LogP4_exact hBridge19
theorem q11EdgeS003G032082E2LogP6_exact : (q11EdgeS003G032082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082E2LogP6 := by
  have hBridge1 : q11EdgeS003G032082E2LogP6 = N3.frac (1326935573230745206950352623903409740763920471414251165537634534537970538386292467425442959232657187308232418813818884636154941650390625) (33213605849041523592940895251043355115351459562165378417423165509008624368400737959209595632595353938600292398198492619377593186014062063092464766561) := rfl
  have hBridge2 : q11EdgeS003G032082E2LogP5 = N3.frac (40029011380043707881618175310751230798944818982983028569820472118159177283931926908168061862817993012041494140625) (5858188693214160456725456192666474529672635589958103050857413918492348146387444829322248510452350722437919178340713140426449) := rfl
  have hBridge3 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hInt4 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge8 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge10 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge9.trans hBridge8
  have hInt11 : (5858188693214160456725456192666474529672635589958103050857413918492348146387444829322248510452350722437919178340713140426449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33213605849041523592940895251043355115351459562165378417423165509008624368400737959209595632595353938600292398198492619377593186014062063092464766561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40029011380043707881618175310751230798944818982983028569820472118159177283931926908168061862817993012041494140625 : Int) * (33149346623441298670225 : Int) * (33213605849041523592940895251043355115351459562165378417423165509008624368400737959209595632595353938600292398198492619377593186014062063092464766561 : Int) = (1326935573230745206950352623903409740763920471414251165537634534537970538386292467425442959232657187308232418813818884636154941650390625 : Int) * 5858188693214160456725456192666474529672635589958103050857413918492348146387444829322248510452350722437919178340713140426449 * 5669603283266471383417489 := rfl
  have hBridge15 : (q11EdgeS003G032082E2LogP5 * (q11EdgeS003G032082E2LogY ^ 2)) = N3.frac (1326935573230745206950352623903409740763920471414251165537634534537970538386292467425442959232657187308232418813818884636154941650390625) (33213605849041523592940895251043355115351459562165378417423165509008624368400737959209595632595353938600292398198492619377593186014062063092464766561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33213605849041523592940895251043355115351459562165378417423165509008624368400737959209595632595353938600292398198492619377593186014062063092464766561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33213605849041523592940895251043355115351459562165378417423165509008624368400737959209595632595353938600292398198492619377593186014062063092464766561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1326935573230745206950352623903409740763920471414251165537634534537970538386292467425442959232657187308232418813818884636154941650390625 : Int) * 33213605849041523592940895251043355115351459562165378417423165509008624368400737959209595632595353938600292398198492619377593186014062063092464766561 = (1326935573230745206950352623903409740763920471414251165537634534537970538386292467425442959232657187308232418813818884636154941650390625 : Int) * 33213605849041523592940895251043355115351459562165378417423165509008624368400737959209595632595353938600292398198492619377593186014062063092464766561 := rfl
  have hBridge19 : (q11EdgeS003G032082E2LogP5 * (q11EdgeS003G032082E2LogY ^ 2)) = q11EdgeS003G032082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E2LogY ^ 2) 5 q11EdgeS003G032082E2LogP5 q11EdgeS003G032082E2LogP6 q11EdgeS003G032082E2LogP5_exact hBridge19
def q11EdgeS003G032082E2LogPositive : QI := ⟨((-1355770187159 : Rat) / 1099511627776), ((-1355770187157 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G032082E2LogPositive_exact : logPos q11EdgeS003G032082E2LogArgument q11EdgeS003G032082E2LogK = q11EdgeS003G032082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082E2LogArgument q11EdgeS003G032082E2LogK q11EdgeS003G032082E2LogDown q11EdgeS003G032082E2LogUp q11EdgeS003G032082E2LogY q11EdgeS003G032082E2LogH0 q11EdgeS003G032082E2LogP6 q11EdgeS003G032082E2LogPositive
    q11EdgeS003G032082E2LogDown_exact q11EdgeS003G032082E2LogUp_exact q11EdgeS003G032082E2LogY_exact q11EdgeS003G032082E2LogH0_exact q11EdgeS003G032082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082E2LogDown = N3.frac (1281581248041) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082E2LogUp = N3.frac (640790624021) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G032082E2LogY = N3.frac (182069620265) (2381092875817) := rfl
  have hBridge7 : q11EdgeS003G032082E2LogH0 = N3.frac (4067664844708090934272609101873822565223018228995211413255860595267459322130144111661452397479104904367760369960059562627459132) (4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157) := rfl
  have hBridge8 : q11EdgeS003G032082E2LogP6 = N3.frac (1326935573230745206950352623903409740763920471414251165537634534537970538386292467425442959232657187308232418813818884636154941650390625) (33213605849041523592940895251043355115351459562165378417423165509008624368400737959209595632595353938600292398198492619377593186014062063092464766561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1281581248041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281581248040 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2381092875817 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2381092875816 rfl
  have hInt15 : (0 : Int) * 2381092875817 ≤ (182069620265 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182069620265 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G032082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182069620265 : Int) * (4067664844708090934272609101873822565223018228995211413255860595267459322130144111661452397479104904367760369960059562627459132 : Int) * (9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269 : Int) = (740598193641292311176103013168949574394143123990330954514888525866123174891569649319926396247394473210337270467143957784363469825046509980 : Int) * 2381092875817 * 4059724764397413196510741141517866849063136463840965414244187845515197265446499266720318217743479050649477990590114206315529157 := rfl
  have hBridge21 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogH0) = N3.frac (740598193641292311176103013168949574394143123990330954514888525866123174891569649319926396247394473210337270467143957784363469825046509980) (9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (740598193641292311176103013168949574394143123990330954514888525866123174891569649319926396247394473210337270467143957784363469825046509980 : Int) * (9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269 : Int) = (1481196387282584622352206026337899148788286247980661909029777051732246349783139298639852792494788946420674540934287915568726939650093019960 : Int) * 1 * 9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogH0)) = N3.frac (1481196387282584622352206026337899148788286247980661909029777051732246349783139298639852792494788946420674540934287915568726939650093019960) (9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33213605849041523592940895251043355115351459562165378417423165509008624368400737959209595632595353938600292398198492619377593186014062063092464766561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79084680267346613384962890753813380601360584613564744583694189420480910018010418408399411705078154653134747870103532501068242539898126461210757027393479067155337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182069620265 : Int) * (1326935573230745206950352623903409740763920471414251165537634534537970538386292467425442959232657187308232418813818884636154941650390625 : Int) * (79084680267346613384962890753813380601360584613564744583694189420480910018010418408399411705078154653134747870103532501068242539898126461210757027393479067155337 : Int) = (241594655934241879052419540941940173539589091243052497218770774269678323147749875425380281786907769880132854001794446060190572915989853482666015625 : Int) * 2381092875817 * 33213605849041523592940895251043355115351459562165378417423165509008624368400737959209595632595353938600292398198492619377593186014062063092464766561 := rfl
  have hBridge31 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogP6) = N3.frac (241594655934241879052419540941940173539589091243052497218770774269678323147749875425380281786907769880132854001794446060190572915989853482666015625) (79084680267346613384962890753813380601360584613564744583694189420480910018010418408399411705078154653134747870103532501068242539898126461210757027393479067155337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2381092875817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (182069620265 : Int) * (182069620265 : Int) * (5669603283266471383417489 : Int) = (33149346623441298670225 : Int) * 2381092875817 * 2381092875817 := rfl
  have hBridge36 : (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) = N3.frac (33149346623441298670225) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G032082E2LogY ^ 2) = (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogY) := pow_two q11EdgeS003G032082E2LogY
  have hBridge38 : (q11EdgeS003G032082E2LogY ^ 2) = N3.frac (33149346623441298670225) (5669603283266471383417489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5669603283266471383417489 - (33149346623441298670225 : Int) * 1) * (5669603283266471383417489 : Int) = (5636453936643030084747264 : Int) * 1 * 5669603283266471383417489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G032082E2LogY ^ 2)) = N3.frac (5636453936643030084747264) (5669603283266471383417489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (79084680267346613384962890753813380601360584613564744583694189420480910018010418408399411705078154653134747870103532501068242539898126461210757027393479067155337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5669603283266471383417489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (78622283632554929021381657798322185728185103829234966101030008957629988069808144748540844988397928892462976844352672459588120282956790653761094115014908326182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5636453936643030084747264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (241594655934241879052419540941940173539589091243052497218770774269678323147749875425380281786907769880132854001794446060190572915989853482666015625 : Int) * 5669603283266471383417489 * (78622283632554929021381657798322185728185103829234966101030008957629988069808144748540844988397928892462976844352672459588120282956790653761094115014908326182912 : Int) = (241594655934241879052419540941940173539589091243052497218770774269678323147749875425380281786907769880132854001794446060190572915989853482666015625 : Int) * 79084680267346613384962890753813380601360584613564744583694189420480910018010418408399411705078154653134747870103532501068242539898126461210757027393479067155337 * (5636453936643030084747264 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogP6) / ((1 : Rat) - (q11EdgeS003G032082E2LogY ^ 2))) = N3.frac (241594655934241879052419540941940173539589091243052497218770774269678323147749875425380281786907769880132854001794446060190572915989853482666015625) (78622283632554929021381657798322185728185103829234966101030008957629988069808144748540844988397928892462976844352672459588120282956790653761094115014908326182912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78622283632554929021381657798322185728185103829234966101030008957629988069808144748540844988397928892462976844352672459588120282956790653761094115014908326182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39311141816277464510690828899161092864092551914617483050515004478814994034904072374270422494198964446231488422176336229794060141478395326880547057507454163091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (241594655934241879052419540941940173539589091243052497218770774269678323147749875425380281786907769880132854001794446060190572915989853482666015625 : Int) * (39311141816277464510690828899161092864092551914617483050515004478814994034904072374270422494198964446231488422176336229794060141478395326880547057507454163091456 : Int) = (241594655934241879052419540941940173539589091243052497218770774269678323147749875425380281786907769880132854001794446060190572915989853482666015625 : Int) * 1 * 78622283632554929021381657798322185728185103829234966101030008957629988069808144748540844988397928892462976844352672459588120282956790653761094115014908326182912 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogP6) / ((1 : Rat) - (q11EdgeS003G032082E2LogY ^ 2)))) = N3.frac (241594655934241879052419540941940173539589091243052497218770774269678323147749875425380281786907769880132854001794446060190572915989853482666015625) (39311141816277464510690828899161092864092551914617483050515004478814994034904072374270422494198964446231488422176336229794060141478395326880547057507454163091456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS003G032082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G032082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS003G032082E2LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge65 : (q11EdgeS003G032082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((640790624021 : Int) * 1099511627776 - (1281581248041 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G032082E2LogUp - q11EdgeS003G032082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1281581248041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1281581248041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1281581248041 : Int) = (1 : Int) * 1099511627776 * (1281581248041 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G032082E2LogUp - q11EdgeS003G032082E2LogDown) / q11EdgeS003G032082E2LogDown) = N3.frac (1) (1281581248041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39311141816277464510690828899161092864092551914617483050515004478814994034904072374270422494198964446231488422176336229794060141478395326880547057507454163091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3026957919853364767323193825235404150535126497425546194889655344868754540687613572818822532053320262359824608507577889694142630893836440169802123428073970558042112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1481196387282584622352206026337899148788286247980661909029777051732246349783139298639852792494788946420674540934287915568726939650093019960 : Int) * 39311141816277464510690828899161092864092551914617483050515004478814994034904072374270422494198964446231488422176336229794060141478395326880547057507454163091456 - (241594655934241879052419540941940173539589091243052497218770774269678323147749875425380281786907769880132854001794446060190572915989853482666015625 : Int) * 9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269) * (3026957919853364767323193825235404150535126497425546194889655344868754540687613572818822532053320262359824608507577889694142630893836440169802123428073970558042112 : Int) = (463816400446667968175483446376965850200766917229942892907270984790421643162753139260799206594607681735328729820277232865593093743490275427856578538136256222762955 : Int) * 9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269 * 39311141816277464510690828899161092864092551914617483050515004478814994034904072374270422494198964446231488422176336229794060141478395326880547057507454163091456 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogP6) / ((1 : Rat) - (q11EdgeS003G032082E2LogY ^ 2))))) = N3.frac (463816400446667968175483446376965850200766917229942892907270984790421643162753139260799206594607681735328729820277232865593093743490275427856578538136256222762955) (3026957919853364767323193825235404150535126497425546194889655344868754540687613572818822532053320262359824608507577889694142630893836440169802123428073970558042112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G032082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3026957919853364767323193825235404150535126497425546194889655344868754540687613572818822532053320262359824608507577889694142630893836440169802123428073970558042112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1443366012503321059857937729470922541873515366280339333958461449083688040107542787942324892069492465190803817991055435988494220206182689747716008867299065856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((463816400446667968175483446376965850200766917229942892907270984790421643162753139260799206594607681735328729820277232865593093743490275427856578538136256222762955 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 3026957919853364767323193825235404150535126497425546194889655344868754540687613572818822532053320262359824608507577889694142630893836440169802123428073970558042112) * (1443366012503321059857937729470922541873515366280339333958461449083688040107542787942324892069492465190803817991055435988494220206182689747716008867299065856000000000000000000000 : Int) = (-1779765269848463732644314007944160118181953771379943862316682401263842059000349330124197138050047651089606137230695663167987725155468596467096886771275302767843957010229942829241 : Int) * 3026957919853364767323193825235404150535126497425546194889655344868754540687613572818822532053320262359824608507577889694142630893836440169802123428073970558042112 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogP6) / ((1 : Rat) - (q11EdgeS003G032082E2LogY ^ 2))))) + ((q11EdgeS003G032082E2LogK : Rat) * L2.hi)) = N3.frac (-1779765269848463732644314007944160118181953771379943862316682401263842059000349330124197138050047651089606137230695663167987725155468596467096886771275302767843957010229942829241) (1443366012503321059857937729470922541873515366280339333958461449083688040107542787942324892069492465190803817991055435988494220206182689747716008867299065856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39311141816277464510690828899161092864092551914617483050515004478814994034904072374270422494198964446231488422176336229794060141478395326880547057507454163091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1008985973284454922441064608411801383511708832475182064963218448289584846895871190939607510684440087453274869502525963231380876964612146723267374476024656852680704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1481196387282584622352206026337899148788286247980661909029777051732246349783139298639852792494788946420674540934287915568726939650093019960 : Int) * 39311141816277464510690828899161092864092551914617483050515004478814994034904072374270422494198964446231488422176336229794060141478395326880547057507454163091456 + (241594655934241879052419540941940173539589091243052497218770774269678323147749875425380281786907769880132854001794446060190572915989853482666015625 : Int) * 9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269) * (1008985973284454922441064608411801383511708832475182064963218448289584846895871190939607510684440087453274869502525963231380876964612146723267374476024656852680704 : Int) = (154605466815568391250832439875446640936690658672222663209107471624997777953996889907521320025141063432907971205612924441703123362727848258695213658524195596389735 : Int) * 9666581714284529363155387174586834952123031874889000371936327932555338382760059263550264226912196529109658550244061500406309784147243696269 * 39311141816277464510690828899161092864092551914617483050515004478814994034904072374270422494198964446231488422176336229794060141478395326880547057507454163091456 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogP6) / ((1 : Rat) - (q11EdgeS003G032082E2LogY ^ 2))))) = N3.frac (154605466815568391250832439875446640936690658672222663209107471624997777953996889907521320025141063432907971205612924441703123362727848258695213658524195596389735) (1008985973284454922441064608411801383511708832475182064963218448289584846895871190939607510684440087453274869502525963231380876964612146723267374476024656852680704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1008985973284454922441064608411801383511708832475182064963218448289584846895871190939607510684440087453274869502525963231380876964612146723267374476024656852680704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1281581248041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3026957919853364767323193825235404150535126497425546194889655344868754540687613572818822532053320262359824608507577889694142630893836440169802123428073970558042112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((154605466815568391250832439875446640936690658672222663209107471624997777953996889907521320025141063432907971205612924441703123362727848258695213658524195596389735 : Int) * 1281581248041 + (1 : Int) * 1008985973284454922441064608411801383511708832475182064963218448289584846895871190939607510684440087453274869502525963231380876964612146723267374476024656852680704) * (3026957919853364767323193825235404150535126497425546194889655344868754540687613572818822532053320262359824608507577889694142630893836440169802123428073970558042112 : Int) = (463816400449067066862653475055517044674950528105216577583717867759052263051802237911103294319090830033152165046160768445238793275381143566340985668138916373162037 : Int) * 1008985973284454922441064608411801383511708832475182064963218448289584846895871190939607510684440087453274869502525963231380876964612146723267374476024656852680704 * 1281581248041 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogP6) / ((1 : Rat) - (q11EdgeS003G032082E2LogY ^ 2))))) + ((q11EdgeS003G032082E2LogUp - q11EdgeS003G032082E2LogDown) / q11EdgeS003G032082E2LogDown)) = N3.frac (463816400449067066862653475055517044674950528105216577583717867759052263051802237911103294319090830033152165046160768445238793275381143566340985668138916373162037) (3026957919853364767323193825235404150535126497425546194889655344868754540687613572818822532053320262359824608507577889694142630893836440169802123428073970558042112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G032082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3026957919853364767323193825235404150535126497425546194889655344868754540687613572818822532053320262359824608507577889694142630893836440169802123428073970558042112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1443366012503321059857937729470922541873515366280339333958461449083688040107542787942324892069492465190803817991055435988494220206182689747716008867299065856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((463816400449067066862653475055517044674950528105216577583717867759052263051802237911103294319090830033152165046160768445238793275381143566340985668138916373162037 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 3026957919853364767323193825235404150535126497425546194889655344868754540687613572818822532053320262359824608507577889694142630893836440169802123428073970558042112) * (1443366012503321059857937729470922541873515366280339333958461449083688040107542787942324892069492465190803817991055435988494220206182689747716008867299065856000000000000000000000 : Int) = (-1779765269847319753241188271460463216856332167163490075000590322118657679289756865038194026780164316241459183509653899812558386343162180948396910617047887191510583822756575166279 : Int) * 3026957919853364767323193825235404150535126497425546194889655344868754540687613572818822532053320262359824608507577889694142630893836440169802123428073970558042112 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogP6) / ((1 : Rat) - (q11EdgeS003G032082E2LogY ^ 2))))) + ((q11EdgeS003G032082E2LogUp - q11EdgeS003G032082E2LogDown) / q11EdgeS003G032082E2LogDown)) + ((q11EdgeS003G032082E2LogK : Rat) * L2.lo)) = N3.frac (-1779765269847319753241188271460463216856332167163490075000590322118657679289756865038194026780164316241459183509653899812558386343162180948396910617047887191510583822756575166279) (1443366012503321059857937729470922541873515366280339333958461449083688040107542787942324892069492465190803817991055435988494220206182689747716008867299065856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1443366012503321059857937729470922541873515366280339333958461449083688040107542787942324892069492465190803817991055435988494220206182689747716008867299065856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1355770187159 : Int) * 1443366012503321059857937729470922541873515366280339333958461449083688040107542787942324892069492465190803817991055435988494220206182689747716008867299065856000000000000000000000 ≤ (-1779765269848463732644314007944160118181953771379943862316682401263842059000349330124197138050047651089606137230695663167987725155468596467096886771275302767843957010229942829241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290875900011913730998077788827417729213858647576789742258701247327660778679279916111794961978240982143174395367160479449485678619183035811688964715639140821109275765809279401984 rfl
  have hInt114 : (-1779765269848463732644314007944160118181953771379943862316682401263842059000349330124197138050047651089606137230695663167987725155468596467096886771275302767843957010229942829241 : Int) * 1099511627776 < ((-1355770187159 : Int)+1) * 1443366012503321059857937729470922541873515366280339333958461449083688040107542787942324892069492465190803817991055435988494220206182689747716008867299065856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1152490112491407328859859940643504812659656718703549591699760201756027261428262871830529930091251483047629422623894956539008541586999653936027044151659925034890724234190720598015 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogP6) / ((1 : Rat) - (q11EdgeS003G032082E2LogY ^ 2))))) + ((q11EdgeS003G032082E2LogK : Rat) * L2.hi))) = N3.frac (-1355770187159) 1099511627776 := root129_rdn_cert (-1355770187159 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1443366012503321059857937729470922541873515366280339333958461449083688040107542787942324892069492465190803817991055435988494220206182689747716008867299065856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1355770187157 : Int)-1) * 1443366012503321059857937729470922541873515366280339333958461449083688040107542787942324892069492465190803817991055435988494220206182689747716008867299065856000000000000000000000 < (-1779765269847319753241188271460463216856332167163490075000590322118657679289756865038194026780164316241459183509653899812558386343162180948396910617047887191510583822756575166279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105328543181588094728550522097957454405872015492954588322139765486361814643465834319346014410071380030740026781605008327432926266638494770943079868264409956825367517678845034495 rfl
  have hInt118 : (-1779765269847319753241188271460463216856332167163490075000590322118657679289756865038194026780164316241459183509653899812558386343162180948396910617047887191510583822756575166279 : Int) * 1099511627776 ≤ (-1355770187157 : Int) * 1443366012503321059857937729470922541873515366280339333958461449083688040107542787942324892069492465190803817991055435988494220206182689747716008867299065856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1338037469321732965129387207372965087467643350787384745636321683597326225464076953622978877659421085160063791209450427661061293939544194976772928999034655899174632482321154965504 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogP6) / ((1 : Rat) - (q11EdgeS003G032082E2LogY ^ 2))))) + ((q11EdgeS003G032082E2LogUp - q11EdgeS003G032082E2LogDown) / q11EdgeS003G032082E2LogDown)) + ((q11EdgeS003G032082E2LogK : Rat) * L2.lo))) = N3.frac (-1355770187157) 1099511627776 := root129_rup_cert (-1355770187157 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G032082E2LogPositive.lo = N3.frac (-1355770187159) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G032082E2LogPositive.hi = N3.frac (-1355770187157) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1355770187159 : Int) * 1099511627776 = (-1355770187159 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogP6) / ((1 : Rat) - (q11EdgeS003G032082E2LogY ^ 2))))) + ((q11EdgeS003G032082E2LogK : Rat) * L2.hi))) = q11EdgeS003G032082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1355770187157 : Int) * 1099511627776 = (-1355770187157 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082E2LogY * q11EdgeS003G032082E2LogP6) / ((1 : Rat) - (q11EdgeS003G032082E2LogY ^ 2))))) + ((q11EdgeS003G032082E2LogUp - q11EdgeS003G032082E2LogDown) / q11EdgeS003G032082E2LogDown)) + ((q11EdgeS003G032082E2LogK : Rat) * L2.lo))) = q11EdgeS003G032082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G032082E2LogValue : QI := ⟨((-1355770187159 : Rat) / 1099511627776), ((-1355770187157 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G032082E2LogValue_exact : logI q11EdgeS003G032082E2LogArgument = q11EdgeS003G032082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082E2LogArgument q11EdgeS003G032082E2LogK q11EdgeS003G032082E2LogPositive q11EdgeS003G032082E2LogValue q11EdgeS003G032082E2LogK_exact q11EdgeS003G032082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082E2LogArgument = N3.frac (493263772232386227833408913196250977959761) (1692750276922759972597369339463394025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt7 : (0 : Int) * 1692750276922759972597369339463394025000000 < (493263772232386227833408913196250977959761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493263772232386227833408913196250977959760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082E2LogPositive.lo = N3.frac (-1355770187159) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G032082E2LogPositive.hi = N3.frac (-1355770187157) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G032082E2LogValue.lo = N3.frac (-1355770187159) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G032082E2LogValue.hi = N3.frac (-1355770187157) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1355770187159 : Int) * 1099511627776 = (-1355770187159 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G032082E2LogPositive.lo = q11EdgeS003G032082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1355770187157 : Int) * 1099511627776 = (-1355770187157 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G032082E2LogPositive.hi = q11EdgeS003G032082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082E2AtanMagnitude : Rat := ((398216445594687308681 : Rat) / 578521766825000000000)
def q11EdgeS003G032082E2AtanReduced : Rat := ((398216445594687308681 : Rat) / 578521766825000000000)
def q11EdgeS003G032082E2AtanRatio : Rat := ((-142699518096250765276 : Rat) / 3508736404084061926043)
def q11EdgeS003G032082E2AtanDown : Rat := ((-1397402809 : Rat) / 34359738368)
def q11EdgeS003G032082E2AtanUp : Rat := ((-44716889887 : Rat) / 1099511627776)
def q11EdgeS003G032082E2AtanIndex : Nat := 3
theorem q11EdgeS003G032082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082E2AtanArgument = q11EdgeS003G032082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082E2AtanArgument = N3.frac (398216445594687308681) (578521766825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (0 : Int) * 578521766825000000000 ≤ (398216445594687308681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398216445594687308681 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082E2AtanMagnitude = N3.frac (398216445594687308681) (578521766825000000000) := rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (398216445594687308681 : Int) * 578521766825000000000 = (398216445594687308681 : Int) * 578521766825000000000 := rfl
  have hBridge11 : q11EdgeS003G032082E2AtanArgument = q11EdgeS003G032082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082E2AtanMagnitude = q11EdgeS003G032082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G032082E2AtanMagnitude = N3.frac (398216445594687308681) (578521766825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (398216445594687308681 : Int) * 1 ≤ (1 : Int) * 578521766825000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180305321230312691319 rfl
  have hBridge6 : q11EdgeS003G032082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082E2AtanReduced = N3.frac (398216445594687308681) (578521766825000000000) := rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (398216445594687308681 : Int) * 578521766825000000000 = (398216445594687308681 : Int) * 578521766825000000000 := rfl
  have hBridge11 : q11EdgeS003G032082E2AtanMagnitude = q11EdgeS003G032082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082E2AtanIndex_exact : atIdx q11EdgeS003G032082E2AtanReduced = q11EdgeS003G032082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G032082E2AtanReduced = N3.frac (398216445594687308681) (578521766825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt12 : (1 : Int) * 578521766825000000000 ≤ (398216445594687308681 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2607209797932498469448 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt24 : (3 : Int) * 578521766825000000000 ≤ (398216445594687308681 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1450166264282498469448 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt36 : (5 : Int) * 578521766825000000000 ≤ (398216445594687308681 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293122730632498469448 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G032082E2AtanIndex]
theorem q11EdgeS003G032082E2AtanRatio_exact : (q11EdgeS003G032082E2AtanReduced - (q11EdgeS003G032082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082E2AtanReduced * ((q11EdgeS003G032082E2AtanIndex : Rat) / 4)) = q11EdgeS003G032082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G032082E2AtanReduced = N3.frac (398216445594687308681) (578521766825000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G032082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G032082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G032082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((398216445594687308681 : Int) * 4 - (3 : Int) * 578521766825000000000) * (578521766825000000000 : Int) = (-35674879524062691319 : Int) * 578521766825000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS003G032082E2AtanReduced - ((q11EdgeS003G032082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-35674879524062691319) (578521766825000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2314087067300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (398216445594687308681 : Int) * (3 : Int) * (2314087067300000000000 : Int) = (1194649336784061926043 : Int) * 578521766825000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS003G032082E2AtanReduced * ((q11EdgeS003G032082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1194649336784061926043) (2314087067300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2314087067300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2314087067300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2314087067300000000000 + (1194649336784061926043 : Int) * 1) * (2314087067300000000000 : Int) = (3508736404084061926043 : Int) * 1 * 2314087067300000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082E2AtanReduced * ((q11EdgeS003G032082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3508736404084061926043) (2314087067300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2314087067300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3508736404084061926043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3508736404084061926043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-35674879524062691319 : Int) * 2314087067300000000000 * (3508736404084061926043 : Int) = (-142699518096250765276 : Int) * 578521766825000000000 * (3508736404084061926043 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082E2AtanReduced - ((q11EdgeS003G032082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082E2AtanReduced * ((q11EdgeS003G032082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-142699518096250765276) (3508736404084061926043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082E2AtanRatio = N3.frac (-142699518096250765276) (3508736404084061926043) := rfl
  have hInt35 : (3508736404084061926043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3508736404084061926043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-142699518096250765276 : Int) * 3508736404084061926043 = (-142699518096250765276 : Int) * 3508736404084061926043 := rfl
  have hBridge38 : ((q11EdgeS003G032082E2AtanReduced - ((q11EdgeS003G032082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082E2AtanReduced * ((q11EdgeS003G032082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082E2AtanDown_exact : rdn q11EdgeS003G032082E2AtanRatio = q11EdgeS003G032082E2AtanDown := by
  have hBridge1 : q11EdgeS003G032082E2AtanRatio = N3.frac (-142699518096250765276) (3508736404084061926043) := rfl
  have hInt2 : 0 < (3508736404084061926043 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-44716889888 : Int) * 3508736404084061926043 ≤ (-142699518096250765276 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2584623071337572647008 rfl
  have hInt4 : (-142699518096250765276 : Int) * 1099511627776 < ((-44716889888 : Int)+1) * 3508736404084061926043 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924113332746489279034 rfl
  have hBridge5 : (rdn q11EdgeS003G032082E2AtanRatio) = N3.frac (-44716889888) 1099511627776 := root129_rdn_cert (-44716889888 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-44716889888 : Int) * 34359738368 = (-1397402809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082E2AtanRatio) = q11EdgeS003G032082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082E2AtanUp_exact : rup q11EdgeS003G032082E2AtanRatio = q11EdgeS003G032082E2AtanUp := by
  have hBridge1 : q11EdgeS003G032082E2AtanRatio = N3.frac (-142699518096250765276) (3508736404084061926043) := rfl
  have hInt2 : 0 < (3508736404084061926043 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-44716889887 : Int)-1) * 3508736404084061926043 < (-142699518096250765276 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2584623071337572647007 rfl
  have hInt4 : (-142699518096250765276 : Int) * 1099511627776 ≤ (-44716889887 : Int) * 3508736404084061926043 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 924113332746489279035 rfl
  have hBridge5 : (rup q11EdgeS003G032082E2AtanRatio) = N3.frac (-44716889887) 1099511627776 := root129_rup_cert (-44716889887 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082E2AtanUp = N3.frac (-44716889887) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-44716889887 : Int) * 1099511627776 = (-44716889887 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082E2AtanRatio) = q11EdgeS003G032082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082E2AtanH0 : Rat := ((722054139607590878282187569066196329360595714357977515615295185704559263923932512265227319702128966113472767 : Rat) / (315 * 2 ^ 350))
def q11EdgeS003G032082E2AtanH1 : Rat := ((203778038818679429177657820123264582672067579496847754145676123289609661254396214774353 : Rat) / (315 * 2 ^ 280))
def q11EdgeS003G032082E2AtanH2 : Rat := ((103544467294449026657427329124569421084366329426302474983591919967 : Rat) / (315 * 2 ^ 210))
def q11EdgeS003G032082E2AtanH3 : Rat := ((12528053338420783180547443139925795379284989 : Rat) / (63 * 2 ^ 140))
def q11EdgeS003G032082E2AtanH4 : Rat := ((1178993928763283138485 : Rat) / (9 * 2 ^ 70))
def q11EdgeS003G032082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082E2AtanP1 : Rat := ((1952734610601090481 : Rat) / (1 * 2 ^ 70))
def q11EdgeS003G032082E2AtanP2 : Rat := ((3813172459439392472341804586348811361 : Rat) / (1 * 2 ^ 140))
def q11EdgeS003G032082E2AtanP3 : Rat := ((7446113837738184545895686977167771992202317264761754641 : Rat) / (1 * 2 ^ 210))
def q11EdgeS003G032082E2AtanP4 : Rat := ((14540284205427065229644442710800993206693327129592030825799072457562672321 : Rat) / (1 * 2 ^ 280))
def q11EdgeS003G032082E2AtanP5 : Rat := ((28393316215913806531571158724848673785097256443895338197541552836626778158175928603075276401 : Rat) / (1 * 2 ^ 350))
def q11EdgeS003G032082E2AtanP6 : Rat := ((55444611284556074892451789142418521796405750851736150623635805488042710374317094752692307670193114581085038881 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS003G032082E2AtanH6_exact : hsum (-q11EdgeS003G032082E2AtanDown ^ 2) 6 0 = q11EdgeS003G032082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1397402809 : Int) * (-1397402809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2AtanDown ^ 2) = (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) := pow_two q11EdgeS003G032082E2AtanDown
  have hBridge8 : (q11EdgeS003G032082E2AtanDown ^ 2) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E2AtanDown ^ 2)) = N3.frac (-1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082E2AtanH5_exact : hsum (-q11EdgeS003G032082E2AtanDown ^ 2) 5 1 = q11EdgeS003G032082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1397402809 : Int) * (-1397402809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2AtanDown ^ 2) = (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) := pow_two q11EdgeS003G032082E2AtanDown
  have hBridge8 : (q11EdgeS003G032082E2AtanDown ^ 2) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E2AtanDown ^ 2)) = N3.frac (-1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1952734610601090481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH6)) = q11EdgeS003G032082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082E2AtanDown ^ 2) 5 0 q11EdgeS003G032082E2AtanH6 q11EdgeS003G032082E2AtanH5 q11EdgeS003G032082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_17a17524413f8e51 : q11EdgeS003G032082E2AtanH4 = N3.frac (1178993928763283138485) (((9 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanH4_exact : hsum (-q11EdgeS003G032082E2AtanDown ^ 2) 4 2 = q11EdgeS003G032082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1397402809 : Int) * (-1397402809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2AtanDown ^ 2) = (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) := pow_two q11EdgeS003G032082E2AtanDown
  have hBridge8 : (q11EdgeS003G032082E2AtanDown ^ 2) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E2AtanDown ^ 2)) = N3.frac (-1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E2AtanH4 = N3.frac (1178993928763283138485) (((9 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_17a17524413f8e51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1952734610601090481 : Int) * (1 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (-177521328236462771 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH5) = N3.frac (-177521328236462771) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 70 : Nat) : Int) + (-177521328236462771 : Int) * 9) * (((9 * 2 ^ 70 : Nat) : Int) : Int) = (1178993928763283138485 : Int) * 9 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH5)) = N3.frac (1178993928763283138485) (((9 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1178993928763283138485 : Int) * ((9 * 2 ^ 70 : Nat) : Int) = (1178993928763283138485 : Int) * ((9 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH5)) = q11EdgeS003G032082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082E2AtanDown ^ 2) 4 1 q11EdgeS003G032082E2AtanH5 q11EdgeS003G032082E2AtanH4 q11EdgeS003G032082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b81a9a40d054c916 : q11EdgeS003G032082E2AtanH3 = N3.frac (12528053338420783180547443139925795379284989) (((63 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanH3_exact : hsum (-q11EdgeS003G032082E2AtanDown ^ 2) 3 3 = q11EdgeS003G032082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1397402809 : Int) * (-1397402809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2AtanDown ^ 2) = (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) := pow_two q11EdgeS003G032082E2AtanDown
  have hBridge8 : (q11EdgeS003G032082E2AtanDown ^ 2) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E2AtanDown ^ 2)) = N3.frac (-1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E2AtanH3 = N3.frac (12528053338420783180547443139925795379284989) (((63 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b81a9a40d054c916
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082E2AtanH4 = N3.frac (1178993928763283138485) (((9 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_17a17524413f8e51
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1952734610601090481 : Int) * (1178993928763283138485 : Int) * (((9 * 2 ^ 140 : Nat) : Int) : Int) = (-2302262250384619509485484062701138261285 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((9 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH4) = N3.frac (-2302262250384619509485484062701138261285) (((9 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 140 : Nat) : Int) + (-2302262250384619509485484062701138261285 : Int) * 7) * (((63 * 2 ^ 140 : Nat) : Int) : Int) = (12528053338420783180547443139925795379284989 : Int) * 7 * ((9 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH4)) = N3.frac (12528053338420783180547443139925795379284989) (((63 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (12528053338420783180547443139925795379284989 : Int) * ((63 * 2 ^ 140 : Nat) : Int) = (12528053338420783180547443139925795379284989 : Int) * ((63 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH4)) = q11EdgeS003G032082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082E2AtanDown ^ 2) 3 2 q11EdgeS003G032082E2AtanH4 q11EdgeS003G032082E2AtanH3 q11EdgeS003G032082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_005f775b6422df93 : q11EdgeS003G032082E2AtanH2 = N3.frac (103544467294449026657427329124569421084366329426302474983591919967) (((315 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanH2_exact : hsum (-q11EdgeS003G032082E2AtanDown ^ 2) 2 4 = q11EdgeS003G032082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1397402809 : Int) * (-1397402809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2AtanDown ^ 2) = (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) := pow_two q11EdgeS003G032082E2AtanDown
  have hBridge8 : (q11EdgeS003G032082E2AtanDown ^ 2) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E2AtanDown ^ 2)) = N3.frac (-1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E2AtanH2 = N3.frac (103544467294449026657427329124569421084366329426302474983591919967) (((315 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_005f775b6422df93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082E2AtanH3 = N3.frac (12528053338420783180547443139925795379284989) (((63 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b81a9a40d054c916
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1952734610601090481 : Int) * (12528053338420783180547443139925795379284989 : Int) * (((63 * 2 ^ 210 : Nat) : Int) : Int) = (-24463963357390799667145875308732145909206021722611281474089709 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((63 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH3) = N3.frac (-24463963357390799667145875308732145909206021722611281474089709) (((63 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 210 : Nat) : Int) + (-24463963357390799667145875308732145909206021722611281474089709 : Int) * 5) * (((315 * 2 ^ 210 : Nat) : Int) : Int) = (103544467294449026657427329124569421084366329426302474983591919967 : Int) * 5 * ((63 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH3)) = N3.frac (103544467294449026657427329124569421084366329426302474983591919967) (((315 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (103544467294449026657427329124569421084366329426302474983591919967 : Int) * ((315 * 2 ^ 210 : Nat) : Int) = (103544467294449026657427329124569421084366329426302474983591919967 : Int) * ((315 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH3)) = q11EdgeS003G032082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082E2AtanDown ^ 2) 2 3 q11EdgeS003G032082E2AtanH3 q11EdgeS003G032082E2AtanH2 q11EdgeS003G032082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_987585f36e2c6da5 : q11EdgeS003G032082E2AtanH1 = N3.frac (203778038818679429177657820123264582672067579496847754145676123289609661254396214774353) (((315 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanH1_exact : hsum (-q11EdgeS003G032082E2AtanDown ^ 2) 1 5 = q11EdgeS003G032082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1397402809 : Int) * (-1397402809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2AtanDown ^ 2) = (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) := pow_two q11EdgeS003G032082E2AtanDown
  have hBridge8 : (q11EdgeS003G032082E2AtanDown ^ 2) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E2AtanDown ^ 2)) = N3.frac (-1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E2AtanH1 = N3.frac (203778038818679429177657820123264582672067579496847754145676123289609661254396214774353) (((315 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_987585f36e2c6da5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082E2AtanH2 = N3.frac (103544467294449026657427329124569421084366329426302474983591919967) (((315 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_005f775b6422df93
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1952734610601090481 : Int) * (103544467294449026657427329124569421084366329426302474983591919967 : Int) * (((315 * 2 ^ 280 : Nat) : Int) : Int) = (-202194865022123268885680093204902525385138603626895585764179732975288692150677534127 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((315 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH2) = N3.frac (-202194865022123268885680093204902525385138603626895585764179732975288692150677534127) (((315 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 280 : Nat) : Int) + (-202194865022123268885680093204902525385138603626895585764179732975288692150677534127 : Int) * 3) * (((315 * 2 ^ 280 : Nat) : Int) : Int) = (203778038818679429177657820123264582672067579496847754145676123289609661254396214774353 : Int) * 3 * ((315 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH2)) = N3.frac (203778038818679429177657820123264582672067579496847754145676123289609661254396214774353) (((315 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (203778038818679429177657820123264582672067579496847754145676123289609661254396214774353 : Int) * ((315 * 2 ^ 280 : Nat) : Int) = (203778038818679429177657820123264582672067579496847754145676123289609661254396214774353 : Int) * ((315 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH2)) = q11EdgeS003G032082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082E2AtanDown ^ 2) 1 4 q11EdgeS003G032082E2AtanH2 q11EdgeS003G032082E2AtanH1 q11EdgeS003G032082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8cd1de6f27e53cf3 : q11EdgeS003G032082E2AtanH0 = N3.frac (722054139607590878282187569066196329360595714357977515615295185704559263923932512265227319702128966113472767) (((315 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanH0_exact : hsum (-q11EdgeS003G032082E2AtanDown ^ 2) 0 6 = q11EdgeS003G032082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1397402809 : Int) * (-1397402809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E2AtanDown ^ 2) = (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) := pow_two q11EdgeS003G032082E2AtanDown
  have hBridge8 : (q11EdgeS003G032082E2AtanDown ^ 2) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E2AtanDown ^ 2)) = N3.frac (-1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E2AtanH0 = N3.frac (722054139607590878282187569066196329360595714357977515615295185704559263923932512265227319702128966113472767) (((315 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_8cd1de6f27e53cf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082E2AtanH1 = N3.frac (203778038818679429177657820123264582672067579496847754145676123289609661254396214774353) (((315 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_987585f36e2c6da5
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1952734610601090481 : Int) * (203778038818679429177657820123264582672067579496847754145676123289609661254396214774353 : Int) * (((315 * 2 ^ 350 : Nat) : Int) : Int) = (-397924429281647875221012953961056990322257230031038362045298702321442043940202276828524527560625151233793 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((315 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH1) = N3.frac (-397924429281647875221012953961056990322257230031038362045298702321442043940202276828524527560625151233793) (((315 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 350 : Nat) : Int) + (-397924429281647875221012953961056990322257230031038362045298702321442043940202276828524527560625151233793 : Int) * 1) * (((315 * 2 ^ 350 : Nat) : Int) : Int) = (722054139607590878282187569066196329360595714357977515615295185704559263923932512265227319702128966113472767 : Int) * 1 * ((315 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH1)) = N3.frac (722054139607590878282187569066196329360595714357977515615295185704559263923932512265227319702128966113472767) (((315 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (722054139607590878282187569066196329360595714357977515615295185704559263923932512265227319702128966113472767 : Int) * ((315 * 2 ^ 350 : Nat) : Int) = (722054139607590878282187569066196329360595714357977515615295185704559263923932512265227319702128966113472767 : Int) * ((315 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082E2AtanDown ^ 2)) * q11EdgeS003G032082E2AtanH1)) = q11EdgeS003G032082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082E2AtanDown ^ 2) 0 5 q11EdgeS003G032082E2AtanH1 q11EdgeS003G032082E2AtanH0 q11EdgeS003G032082E2AtanH1_exact hBridge33
theorem q11EdgeS003G032082E2AtanP0_exact : (q11EdgeS003G032082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G032082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_06e9777b4dabdc25 : q11EdgeS003G032082E2AtanP1 = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanP1_exact : (q11EdgeS003G032082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G032082E2AtanP1 = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_06e9777b4dabdc25
  have hBridge2 : q11EdgeS003G032082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1397402809 : Int) * (-1397402809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E2AtanDown ^ 2) = (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) := pow_two q11EdgeS003G032082E2AtanDown
  have hBridge10 : (q11EdgeS003G032082E2AtanDown ^ 2) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1952734610601090481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E2AtanP0 * (q11EdgeS003G032082E2AtanDown ^ 2)) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1952734610601090481 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (1952734610601090481 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082E2AtanP0 * (q11EdgeS003G032082E2AtanDown ^ 2)) = q11EdgeS003G032082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E2AtanDown ^ 2) 0 q11EdgeS003G032082E2AtanP0 q11EdgeS003G032082E2AtanP1 q11EdgeS003G032082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a321b5f9d57645e6 : q11EdgeS003G032082E2AtanP2 = N3.frac (3813172459439392472341804586348811361) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanP2_exact : (q11EdgeS003G032082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G032082E2AtanP2 = N3.frac (3813172459439392472341804586348811361) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_a321b5f9d57645e6
  have hBridge2 : q11EdgeS003G032082E2AtanP1 = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_06e9777b4dabdc25
  have hBridge3 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1397402809 : Int) * (-1397402809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E2AtanDown ^ 2) = (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) := pow_two q11EdgeS003G032082E2AtanDown
  have hBridge10 : (q11EdgeS003G032082E2AtanDown ^ 2) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1952734610601090481 : Int) * (1952734610601090481 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (3813172459439392472341804586348811361 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E2AtanP1 * (q11EdgeS003G032082E2AtanDown ^ 2)) = N3.frac (3813172459439392472341804586348811361) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3813172459439392472341804586348811361 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (3813172459439392472341804586348811361 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082E2AtanP1 * (q11EdgeS003G032082E2AtanDown ^ 2)) = q11EdgeS003G032082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E2AtanDown ^ 2) 1 q11EdgeS003G032082E2AtanP1 q11EdgeS003G032082E2AtanP2 q11EdgeS003G032082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_242b82bc4b8793cd : q11EdgeS003G032082E2AtanP3 = N3.frac (7446113837738184545895686977167771992202317264761754641) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanP3_exact : (q11EdgeS003G032082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G032082E2AtanP3 = N3.frac (7446113837738184545895686977167771992202317264761754641) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_242b82bc4b8793cd
  have hBridge2 : q11EdgeS003G032082E2AtanP2 = N3.frac (3813172459439392472341804586348811361) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_a321b5f9d57645e6
  have hBridge3 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1397402809 : Int) * (-1397402809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E2AtanDown ^ 2) = (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) := pow_two q11EdgeS003G032082E2AtanDown
  have hBridge10 : (q11EdgeS003G032082E2AtanDown ^ 2) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3813172459439392472341804586348811361 : Int) * (1952734610601090481 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (7446113837738184545895686977167771992202317264761754641 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E2AtanP2 * (q11EdgeS003G032082E2AtanDown ^ 2)) = N3.frac (7446113837738184545895686977167771992202317264761754641) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7446113837738184545895686977167771992202317264761754641 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (7446113837738184545895686977167771992202317264761754641 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082E2AtanP2 * (q11EdgeS003G032082E2AtanDown ^ 2)) = q11EdgeS003G032082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E2AtanDown ^ 2) 2 q11EdgeS003G032082E2AtanP2 q11EdgeS003G032082E2AtanP3 q11EdgeS003G032082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aace52b053313d7f : q11EdgeS003G032082E2AtanP4 = N3.frac (14540284205427065229644442710800993206693327129592030825799072457562672321) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanP4_exact : (q11EdgeS003G032082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G032082E2AtanP4 = N3.frac (14540284205427065229644442710800993206693327129592030825799072457562672321) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_aace52b053313d7f
  have hBridge2 : q11EdgeS003G032082E2AtanP3 = N3.frac (7446113837738184545895686977167771992202317264761754641) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_242b82bc4b8793cd
  have hBridge3 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1397402809 : Int) * (-1397402809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E2AtanDown ^ 2) = (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) := pow_two q11EdgeS003G032082E2AtanDown
  have hBridge10 : (q11EdgeS003G032082E2AtanDown ^ 2) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7446113837738184545895686977167771992202317264761754641 : Int) * (1952734610601090481 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (14540284205427065229644442710800993206693327129592030825799072457562672321 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E2AtanP3 * (q11EdgeS003G032082E2AtanDown ^ 2)) = N3.frac (14540284205427065229644442710800993206693327129592030825799072457562672321) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14540284205427065229644442710800993206693327129592030825799072457562672321 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (14540284205427065229644442710800993206693327129592030825799072457562672321 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082E2AtanP3 * (q11EdgeS003G032082E2AtanDown ^ 2)) = q11EdgeS003G032082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E2AtanDown ^ 2) 3 q11EdgeS003G032082E2AtanP3 q11EdgeS003G032082E2AtanP4 q11EdgeS003G032082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7548a4e0ec42182c : q11EdgeS003G032082E2AtanP5 = N3.frac (28393316215913806531571158724848673785097256443895338197541552836626778158175928603075276401) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanP5_exact : (q11EdgeS003G032082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G032082E2AtanP5 = N3.frac (28393316215913806531571158724848673785097256443895338197541552836626778158175928603075276401) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_7548a4e0ec42182c
  have hBridge2 : q11EdgeS003G032082E2AtanP4 = N3.frac (14540284205427065229644442710800993206693327129592030825799072457562672321) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_aace52b053313d7f
  have hBridge3 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1397402809 : Int) * (-1397402809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E2AtanDown ^ 2) = (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) := pow_two q11EdgeS003G032082E2AtanDown
  have hBridge10 : (q11EdgeS003G032082E2AtanDown ^ 2) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14540284205427065229644442710800993206693327129592030825799072457562672321 : Int) * (1952734610601090481 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (28393316215913806531571158724848673785097256443895338197541552836626778158175928603075276401 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E2AtanP4 * (q11EdgeS003G032082E2AtanDown ^ 2)) = N3.frac (28393316215913806531571158724848673785097256443895338197541552836626778158175928603075276401) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28393316215913806531571158724848673785097256443895338197541552836626778158175928603075276401 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (28393316215913806531571158724848673785097256443895338197541552836626778158175928603075276401 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082E2AtanP4 * (q11EdgeS003G032082E2AtanDown ^ 2)) = q11EdgeS003G032082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E2AtanDown ^ 2) 4 q11EdgeS003G032082E2AtanP4 q11EdgeS003G032082E2AtanP5 q11EdgeS003G032082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d6a940d7c2c74b66 : q11EdgeS003G032082E2AtanP6 = N3.frac (55444611284556074892451789142418521796405750851736150623635805488042710374317094752692307670193114581085038881) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanP6_exact : (q11EdgeS003G032082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G032082E2AtanP6 = N3.frac (55444611284556074892451789142418521796405750851736150623635805488042710374317094752692307670193114581085038881) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_d6a940d7c2c74b66
  have hBridge2 : q11EdgeS003G032082E2AtanP5 = N3.frac (28393316215913806531571158724848673785097256443895338197541552836626778158175928603075276401) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_7548a4e0ec42182c
  have hBridge3 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1397402809 : Int) * (-1397402809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1952734610601090481 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E2AtanDown ^ 2) = (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanDown) := pow_two q11EdgeS003G032082E2AtanDown
  have hBridge10 : (q11EdgeS003G032082E2AtanDown ^ 2) = N3.frac (1952734610601090481) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28393316215913806531571158724848673785097256443895338197541552836626778158175928603075276401 : Int) * (1952734610601090481 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (55444611284556074892451789142418521796405750851736150623635805488042710374317094752692307670193114581085038881 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E2AtanP5 * (q11EdgeS003G032082E2AtanDown ^ 2)) = N3.frac (55444611284556074892451789142418521796405750851736150623635805488042710374317094752692307670193114581085038881) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55444611284556074892451789142418521796405750851736150623635805488042710374317094752692307670193114581085038881 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (55444611284556074892451789142418521796405750851736150623635805488042710374317094752692307670193114581085038881 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082E2AtanP5 * (q11EdgeS003G032082E2AtanDown ^ 2)) = q11EdgeS003G032082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E2AtanDown ^ 2) 5 q11EdgeS003G032082E2AtanP5 q11EdgeS003G032082E2AtanP6 q11EdgeS003G032082E2AtanP5_exact hBridge19
def q11EdgeS003G032082E2AtanSeries : QI := ⟨((-15485827700929303106575001520231055451397384662846338250951947060300241750509674516789392343814243913258753346930234489510456214423050983171 : Rat) / (4095 * 2 ^ 455)), ((-15485827700582803961162477816244812378721230476454335302816562339698749410739702856614812773688698448311895821081855630333152262818613618941 : Rat) / (4095 * 2 ^ 455))⟩
def q11EdgeS003G032082E2AtanShifted : QI := ⟨((21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317 : Rat) / (390529632568359375 * 2 ^ 455)), ((21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763 : Rat) / (390529632568359375 * 2 ^ 455))⟩
def q11EdgeS003G032082E2AtanPositive : QI := ⟨((21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317 : Rat) / (390529632568359375 * 2 ^ 455)), ((21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763 : Rat) / (390529632568359375 * 2 ^ 455))⟩
def q11EdgeS003G032082E2AtanValue : QI := ⟨((662844691645 : Rat) / 1099511627776), ((662844691647 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a59285042e9538cf : q11EdgeS003G032082E2AtanSeries.lo = N3.frac (-15485827700929303106575001520231055451397384662846338250951947060300241750509674516789392343814243913258753346930234489510456214423050983171) (((4095 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04ddac057fca3e24 : q11EdgeS003G032082E2AtanSeries.hi = N3.frac (-15485827700582803961162477816244812378721230476454335302816562339698749410739702856614812773688698448311895821081855630333152262818613618941) (((4095 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanSeries_exact : atser q11EdgeS003G032082E2AtanRatio = q11EdgeS003G032082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082E2AtanRatio q11EdgeS003G032082E2AtanDown q11EdgeS003G032082E2AtanUp q11EdgeS003G032082E2AtanH0 q11EdgeS003G032082E2AtanP6 q11EdgeS003G032082E2AtanSeries
    q11EdgeS003G032082E2AtanDown_exact q11EdgeS003G032082E2AtanUp_exact q11EdgeS003G032082E2AtanH0_exact q11EdgeS003G032082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082E2AtanDown = N3.frac (-1397402809) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G032082E2AtanUp = N3.frac (-44716889887) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082E2AtanH0 = N3.frac (722054139607590878282187569066196329360595714357977515615295185704559263923932512265227319702128966113472767) (((315 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_8cd1de6f27e53cf3
  have hBridge7 : q11EdgeS003G032082E2AtanP6 = N3.frac (55444611284556074892451789142418521796405750851736150623635805488042710374317094752692307670193114581085038881) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_d6a940d7c2c74b66
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1397402809 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1397402808 rfl
  have hBridge11 : q11EdgeS003G032082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-1397402809 : Int) * (722054139607590878282187569066196329360595714357977515615295185704559263923932512265227319702128966113472767 : Int) * (((315 * 2 ^ 385 : Nat) : Int) : Int) = (-1009000482937725651034306003677984257593985625157199411879654855867727759514275654965855609575296060527232657350802503 : Int) * 34359738368 * ((315 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanH0) = N3.frac (-1009000482937725651034306003677984257593985625157199411879654855867727759514275654965855609575296060527232657350802503) (((315 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G032082E2AtanDown) = N3.frac (1397402809) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1397402809) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1397402809 : Int) * (55444611284556074892451789142418521796405750851736150623635805488042710374317094752692307670193114581085038881 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (77478455552951757372726503044691343411925122343970239408315776381968499389044149664131391051020103888067091600183616729 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G032082E2AtanDown) * q11EdgeS003G032082E2AtanP6) = N3.frac (77478455552951757372726503044691343411925122343970239408315776381968499389044149664131391051020103888067091600183616729) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (77478455552951757372726503044691343411925122343970239408315776381968499389044149664131391051020103888067091600183616729 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (77478455552951757372726503044691343411925122343970239408315776381968499389044149664131391051020103888067091600183616729 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G032082E2AtanDown) * q11EdgeS003G032082E2AtanP6) / (13 : Rat)) = N3.frac (77478455552951757372726503044691343411925122343970239408315776381968499389044149664131391051020103888067091600183616729) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-1009000482937725651034306003677984257593985625157199411879654855867727759514275654965855609575296060527232657350802503 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (77478455552951757372726503044691343411925122343970239408315776381968499389044149664131391051020103888067091600183616729 : Int) * ((315 * 2 ^ 385 : Nat) : Int)) * (((4095 * 2 ^ 455 : Nat) : Int) : Int) = (-15485827700929303106575001520231055451397384662846338250951947060300241750509674516789392343814243913258753346930234489510456214423050983171 : Int) * ((315 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanH0) - (((-q11EdgeS003G032082E2AtanDown) * q11EdgeS003G032082E2AtanP6) / (13 : Rat))) = N3.frac (-15485827700929303106575001520231055451397384662846338250951947060300241750509674516789392343814243913258753346930234489510456214423050983171) (((4095 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-1009000482937725651034306003677984257593985625157199411879654855867727759514275654965855609575296060527232657350802503 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (77478455552951757372726503044691343411925122343970239408315776381968499389044149664131391051020103888067091600183616729 : Int) * ((315 * 2 ^ 385 : Nat) : Int)) * (((4095 * 2 ^ 455 : Nat) : Int) : Int) = (-15485827700929303057763574521871448306579687744690791901439119983598990923270735396149237728716429624855976984787569040028188506307372443901 : Int) * ((315 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanH0) + (((-q11EdgeS003G032082E2AtanDown) * q11EdgeS003G032082E2AtanP6) / (13 : Rat))) = N3.frac (-15485827700929303057763574521871448306579687744690791901439119983598990923270735396149237728716429624855976984787569040028188506307372443901) (((4095 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-44716889887 : Int) * 34359738368 - (-1397402809 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS003G032082E2AtanUp - q11EdgeS003G032082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-15485827700929303057763574521871448306579687744690791901439119983598990923270735396149237728716429624855976984787569040028188506307372443901 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 455 : Nat) : Int)) * (((4095 * 2 ^ 455 : Nat) : Int) : Int) = (-15485827700582803961162477816244812378721230476454335302816562339698749410739702856614812773688698448311895821081855630333152262818613618941 : Int) * ((4095 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanH0) + (((-q11EdgeS003G032082E2AtanDown) * q11EdgeS003G032082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G032082E2AtanUp - q11EdgeS003G032082E2AtanDown)) = N3.frac (-15485827700582803961162477816244812378721230476454335302816562339698749410739702856614812773688698448311895821081855630333152262818613618941) (((4095 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G032082E2AtanSeries.lo = N3.frac (-15485827700929303106575001520231055451397384662846338250951947060300241750509674516789392343814243913258753346930234489510456214423050983171) (((4095 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a59285042e9538cf
  have hBridge53 : q11EdgeS003G032082E2AtanSeries.hi = N3.frac (-15485827700582803961162477816244812378721230476454335302816562339698749410739702856614812773688698448311895821081855630333152262818613618941) (((4095 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_04ddac057fca3e24
  have hInt54 : (((4095 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-15485827700929303106575001520231055451397384662846338250951947060300241750509674516789392343814243913258753346930234489510456214423050983171 : Int) * ((4095 * 2 ^ 455 : Nat) : Int) = (-15485827700929303106575001520231055451397384662846338250951947060300241750509674516789392343814243913258753346930234489510456214423050983171 : Int) * ((4095 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanH0) - (((-q11EdgeS003G032082E2AtanDown) * q11EdgeS003G032082E2AtanP6) / (13 : Rat))) = q11EdgeS003G032082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-15485827700582803961162477816244812378721230476454335302816562339698749410739702856614812773688698448311895821081855630333152262818613618941 : Int) * ((4095 * 2 ^ 455 : Nat) : Int) = (-15485827700582803961162477816244812378721230476454335302816562339698749410739702856614812773688698448311895821081855630333152262818613618941 : Int) * ((4095 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G032082E2AtanDown * q11EdgeS003G032082E2AtanH0) + (((-q11EdgeS003G032082E2AtanDown) * q11EdgeS003G032082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G032082E2AtanUp - q11EdgeS003G032082E2AtanDown)) = q11EdgeS003G032082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d31c3f3825c177d5 : q11EdgeS003G032082E2AtanShifted.lo = N3.frac (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f44b3f075432b5c4 : q11EdgeS003G032082E2AtanShifted.hi = N3.frac (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanShifted_exact : atanS q11EdgeS003G032082E2AtanReduced = q11EdgeS003G032082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082E2AtanReduced q11EdgeS003G032082E2AtanRatio q11EdgeS003G032082E2AtanIndex q11EdgeS003G032082E2AtanSeries q11EdgeS003G032082E2AtanShifted
    q11EdgeS003G032082E2AtanIndex_exact q11EdgeS003G032082E2AtanRatio_exact q11EdgeS003G032082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G032082E2AtanSeries.lo = N3.frac (-15485827700929303106575001520231055451397384662846338250951947060300241750509674516789392343814243913258753346930234489510456214423050983171) (((4095 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a59285042e9538cf
  have hBridge9 : q11EdgeS003G032082E2AtanSeries.hi = N3.frac (-15485827700582803961162477816244812378721230476454335302816562339698749410739702856614812773688698448311895821081855630333152262818613618941) (((4095 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_04ddac057fca3e24
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((4095 * 2 ^ 455 : Nat) : Int) + (-15485827700929303106575001520231055451397384662846338250951947060300241750509674516789392343814243913258753346930234489510456214423050983171 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 455 : Nat) : Int) : Int) = (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G032082E2AtanSeries.lo) = N3.frac (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((4095 * 2 ^ 455 : Nat) : Int) + (-15485827700582803961162477816244812378721230476454335302816562339698749410739702856614812773688698448311895821081855630333152262818613618941 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 455 : Nat) : Int) : Int) = (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G032082E2AtanSeries.hi) = N3.frac (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G032082E2AtanShifted.lo = N3.frac (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d31c3f3825c177d5
  have hBridge21 : q11EdgeS003G032082E2AtanShifted.hi = N3.frac (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f44b3f075432b5c4
  have hInt22 : (((390529632568359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317 : Int) * ((390529632568359375 * 2 ^ 455 : Nat) : Int) = (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317 : Int) * ((390529632568359375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G032082E2AtanSeries.lo) = q11EdgeS003G032082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763 : Int) * ((390529632568359375 * 2 ^ 455 : Nat) : Int) = (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763 : Int) * ((390529632568359375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G032082E2AtanSeries.hi) = q11EdgeS003G032082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G032082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_28fd1387bfc2130e : q11EdgeS003G032082E2AtanPositive.lo = N3.frac (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b28ee0557790e74 : q11EdgeS003G032082E2AtanPositive.hi = N3.frac (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G032082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E2AtanPositive_exact : atanP q11EdgeS003G032082E2AtanMagnitude = q11EdgeS003G032082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082E2AtanMagnitude q11EdgeS003G032082E2AtanReduced q11EdgeS003G032082E2AtanShifted q11EdgeS003G032082E2AtanPositive
    q11EdgeS003G032082E2AtanReduced_exact q11EdgeS003G032082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082E2AtanMagnitude = N3.frac (398216445594687308681) (578521766825000000000) := rfl
  have hInt5 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (398216445594687308681 : Int) * 1 ≤ (1 : Int) * 578521766825000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180305321230312691319 rfl
  have hBridge8 : q11EdgeS003G032082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082E2AtanShifted.lo = N3.frac (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d31c3f3825c177d5
  have hBridge10 : q11EdgeS003G032082E2AtanShifted.hi = N3.frac (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f44b3f075432b5c4
  have hBridge11 : q11EdgeS003G032082E2AtanPositive.lo = N3.frac (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_28fd1387bfc2130e
  have hBridge12 : q11EdgeS003G032082E2AtanPositive.hi = N3.frac (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5b28ee0557790e74
  have hInt13 : (((390529632568359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317 : Int) * ((390529632568359375 * 2 ^ 455 : Nat) : Int) = (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317 : Int) * ((390529632568359375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G032082E2AtanShifted.lo = q11EdgeS003G032082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((390529632568359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : (((390529632568359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt19 : (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763 : Int) * ((390529632568359375 * 2 ^ 455 : Nat) : Int) = (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763 : Int) * ((390529632568359375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G032082E2AtanShifted.hi = q11EdgeS003G032082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G032082E2AtanValue_exact : atanI q11EdgeS003G032082E2AtanArgument = q11EdgeS003G032082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082E2AtanArgument q11EdgeS003G032082E2AtanMagnitude q11EdgeS003G032082E2AtanPositive q11EdgeS003G032082E2AtanValue
    q11EdgeS003G032082E2AtanMagnitude_exact q11EdgeS003G032082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082E2AtanArgument = N3.frac (398216445594687308681) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (0 : Int) * 578521766825000000000 ≤ (398216445594687308681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398216445594687308681 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082E2AtanPositive.lo = N3.frac (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_28fd1387bfc2130e
  have hBridge10 : q11EdgeS003G032082E2AtanPositive.hi = N3.frac (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763) (((390529632568359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5b28ee0557790e74
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (662844691645 : Int) * ((390529632568359375 * 2 ^ 455 : Nat) : Int) ≤ (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27255636303863398637810449547882371097647611691104736794962759233312205777204531638246149539962903626402324173522264927135505559329920738771889386256596992 rfl
  have hInt13 : (21903523143967146245299899203399230036608841353200254239822671229231714398475621643993860509615562122074921028553655925641792574833891972685105284416542317 : Int) * 1099511627776 < ((662844691645 : Int)+1) * ((390529632568359375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9077427367895759282105089921128597752183459744619963606071205191061791840280386526069675077625741404985890254915967478111371804795775261228110613743403007 rfl
  have hBridge14 : (rdn q11EdgeS003G032082E2AtanPositive.lo) = N3.frac (662844691645) 1099511627776 := root129_rdn_cert (662844691645 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((662844691647 : Int)-1) * ((390529632568359375 * 2 ^ 455 : Nat) : Int) < (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27255641462061112240827754782279884512844053658657545129787640671752762731347537176535909237562908460053704627590009616840329936053058552542781662285529087 rfl
  have hInt17 : (21903523144000190978899896102976659653577614980818526964437977070317087034722027966757027267140344695816596770416001160484248747293454068713971241370511763 : Int) * 1099511627776 ≤ (662844691647 : Int) * ((390529632568359375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9077422209698045679087784686731084336987017777067155271246323752621234886137380987779915380025736571334509800848222788406547428072637447457218337714470912 rfl
  have hBridge18 : (rup q11EdgeS003G032082E2AtanPositive.hi) = N3.frac (662844691647) 1099511627776 := root129_rup_cert (662844691647 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082E2AtanValue.lo = N3.frac (662844691645) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G032082E2AtanValue.hi = N3.frac (662844691647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (662844691645 : Int) * 1099511627776 = (662844691645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082E2AtanPositive.lo) = q11EdgeS003G032082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (662844691647 : Int) * 1099511627776 = (662844691647 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082E2AtanPositive.hi) = q11EdgeS003G032082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082E2 : EV := ⟨⟨((-249273037781 : Rat) / 1099511627776), ((-249273037779 : Rat) / 1099511627776)⟩, ⟨((-1355770187159 : Rat) / 2199023255552), ((-1355770187157 : Rat) / 2199023255552)⟩, ⟨((662844691645 : Rat) / 1099511627776), ((662844691647 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G032082E2AtU_exact : edge q11EdgeS003G032082E2U q11EdgeS003G032082Y = q11EdgeS003G032082E2 := by
  refine q11Edge082_exact q11EdgeS003G032082E2U q11EdgeS003G032082Y q11EdgeS003G032082E2LogArgument q11EdgeS003G032082E2AtanArgument q11EdgeS003G032082E2LogValue q11EdgeS003G032082E2AtanValue q11EdgeS003G032082E2
    q11EdgeS003G032082E2LogArgument_exact q11EdgeS003G032082E2AtanArgument_exact q11EdgeS003G032082E2LogValue_exact q11EdgeS003G032082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082E2U = N3.frac (398216445594687308681) (1301057368805372845000) := rfl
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
  have hInt18 : (0 : Int) * 1301057368805372845000 ≤ (398216445594687308681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398216445594687308681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082E2LogValue.lo = N3.frac (-1355770187159) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G032082E2LogValue.hi = N3.frac (-1355770187157) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1355770187159 : Int) * (2199023255552 : Int) = (-1355770187159 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.lo) = N3.frac (-1355770187159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1355770187157 : Int) * (2199023255552 : Int) = (-1355770187157 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.hi) = N3.frac (-1355770187157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082E2AtanValue.lo = N3.frac (662844691645) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G032082E2AtanValue.hi = N3.frac (662844691647) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1355770187159 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3554793442711 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3554793442711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (398216445594687308681 : Int) * (-3554793442711 : Int) * (2861055410810310122681076285440000 : Int) = (-1415577209579676127757671146474191 : Int) * 1301057368805372845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1415577209579676127757671146474191) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (662844691645 : Int) * (4470399079391109566689181696 : Int) = (1198344006690742861491015625 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082E2AtanValue.lo) = N3.frac (1198344006690742861491015625) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1415577209579676127757671146474191 : Int) * 4470399079391109566689181696 + (1198344006690742861491015625 : Int) * 2861055410810310122681076285440000) * (2861055410810310122681076285440000 : Int) = (-648637045297600696403421146474191 : Int) * 2861055410810310122681076285440000 * 4470399079391109566689181696 := rfl
  have hBridge57 : ((q11EdgeS003G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082E2AtanValue.lo)) = N3.frac (-648637045297600696403421146474191) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1355770187157 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3554793442709 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3554793442709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (398216445594687308681 : Int) * (-3554793442709 : Int) * (2861055410810310122681076285440000 : Int) = (-1415577209578879694866481771856829 : Int) * 1301057368805372845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1415577209578879694866481771856829) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (662844691647 : Int) * (4470399079391109566689181696 : Int) = (1198344006694358622533671875 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082E2AtanValue.hi) = N3.frac (1198344006694358622533671875) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1415577209578879694866481771856829 : Int) * 4470399079391109566689181696 + (1198344006694358622533671875 : Int) * 2861055410810310122681076285440000) * (2861055410810310122681076285440000 : Int) = (-648637045294490176444931771856829 : Int) * 2861055410810310122681076285440000 * 4470399079391109566689181696 := rfl
  have hBridge77 : ((q11EdgeS003G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082E2AtanValue.hi)) = N3.frac (-648637045294490176444931771856829) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2861055410810310122681076285440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-249273037781 : Int) * 2861055410810310122681076285440000 ≤ (-648637045297600696403421146474191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1472922985609900379130390625910784 rfl
  have hInt80 : (-648637045297600696403421146474191 : Int) * 1099511627776 < ((-249273037781 : Int)+1) * 2861055410810310122681076285440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1388132425200409743550685659529215 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082E2AtanValue.lo))) = N3.frac (-249273037781) 1099511627776 := root129_rdn_cert (-249273037781 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2861055410810310122681076285440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-249273037779 : Int)-1) * 2861055410810310122681076285440000 < (-648637045294490176444931771856829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031920437587978491985264111517695 rfl
  have hInt84 : (-648637045294490176444931771856829 : Int) * 1099511627776 ≤ (-249273037779 : Int) * 2861055410810310122681076285440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 829134973222331630695812173922304 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082E2AtanValue.hi))) = N3.frac (-249273037779) 1099511627776 := root129_rup_cert (-249273037779 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082E2.g.lo = N3.frac (-249273037781) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-249273037781 : Int) * 1099511627776 = (-249273037781 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082E2AtanValue.lo))) = q11EdgeS003G032082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082E2.g.hi = N3.frac (-249273037779) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-249273037779 : Int) * 1099511627776 = (-249273037779 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082E2AtanValue.hi))) = q11EdgeS003G032082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082E2.l.lo = N3.frac (-1355770187159) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1355770187159 : Int) * 2199023255552 = (-1355770187159 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.lo) = q11EdgeS003G032082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082E2.l.hi = N3.frac (-1355770187157) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1355770187157 : Int) * 2199023255552 = (-1355770187157 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E2LogValue.hi) = q11EdgeS003G032082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082E2.a.lo = N3.frac (662844691645) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (662844691645 : Int) * 1099511627776 = (662844691645 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G032082E2AtanValue.lo = q11EdgeS003G032082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082E2.a.hi = N3.frac (662844691647) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (662844691647 : Int) * 1099511627776 = (662844691647 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G032082E2AtanValue.hi = q11EdgeS003G032082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082E2_exact : edge (q11EdgeS003G032082X - 2) q11EdgeS003G032082Y = q11EdgeS003G032082E2 := by
  rw [q11EdgeS003G032082E2U_exact]
  exact q11EdgeS003G032082E2AtU_exact

end Li2Lean.P0.Q11Data
end
