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
def q11EdgeS003G032082P06U : Rat := ((1699273814400060153681 : Rat) / 1301057368805372845000)
def q11EdgeS003G032082P06LogArgument : Rat := ((3222218930996049753090551145231265337849761 : Rat) / 1692750276922759972597369339463394025000000)
def q11EdgeS003G032082P06AtanArgument : Rat := ((1699273814400060153681 : Rat) / 578521766825000000000)
theorem q11EdgeS003G032082P06U_exact : q11EdgeS003G032082X - pinnedEdge 6 = q11EdgeS003G032082P06U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 32 - (32 : Int) * 1301057368805372845000) * (1301057368805372845000 : Int) = (1699273814400060153681 : Int) * 1301057368805372845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G032082X - pinnedEdge 6) = N3.frac (1699273814400060153681) (1301057368805372845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082P06U = N3.frac (1699273814400060153681) (1301057368805372845000) := rfl
  have hInt9 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1699273814400060153681 : Int) * 1301057368805372845000 = (1699273814400060153681 : Int) * 1301057368805372845000 := rfl
  have hBridge12 : (q11EdgeS003G032082X - pinnedEdge 6) = q11EdgeS003G032082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082P06LogArgument_exact : q11EdgeS003G032082P06U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082P06LogArgument := by
  have hBridge1 : q11EdgeS003G032082P06U = N3.frac (1699273814400060153681) (1301057368805372845000) := rfl
  have hInt2 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1699273814400060153681 : Int) * (1699273814400060153681 : Int) * (1692750276922759972597369339463394025000000 : Int) = (2887531496305730082509926145231265337849761 : Int) * 1301057368805372845000 * 1301057368805372845000 := rfl
  have hBridge6 : (q11EdgeS003G032082P06U * q11EdgeS003G032082P06U) = N3.frac (2887531496305730082509926145231265337849761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06U ^ 2) = (q11EdgeS003G032082P06U * q11EdgeS003G032082P06U) := pow_two q11EdgeS003G032082P06U
  have hBridge8 : (q11EdgeS003G032082P06U ^ 2) = N3.frac (2887531496305730082509926145231265337849761) (1692750276922759972597369339463394025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2887531496305730082509926145231265337849761 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 1692750276922759972597369339463394025000000) * (1692750276922759972597369339463394025000000 : Int) = (3222218930996049753090551145231265337849761 : Int) * 1692750276922759972597369339463394025000000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082P06U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (3222218930996049753090551145231265337849761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082P06LogArgument = N3.frac (3222218930996049753090551145231265337849761) (1692750276922759972597369339463394025000000) := rfl
  have hInt23 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3222218930996049753090551145231265337849761 : Int) * 1692750276922759972597369339463394025000000 = (3222218930996049753090551145231265337849761 : Int) * 1692750276922759972597369339463394025000000 := rfl
  have hBridge26 : ((q11EdgeS003G032082P06U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082P06AtanArgument_exact : q11EdgeS003G032082P06U / q11EdgeS003G032082Y = q11EdgeS003G032082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G032082P06U = N3.frac (1699273814400060153681) (1301057368805372845000) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1699273814400060153681 : Int) * 260211473761074569 * (578521766825000000000 : Int) = (1699273814400060153681 : Int) * 1301057368805372845000 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082P06U / q11EdgeS003G032082Y) = N3.frac (1699273814400060153681) (578521766825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082P06AtanArgument = N3.frac (1699273814400060153681) (578521766825000000000) := rfl
  have hInt10 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1699273814400060153681 : Int) * 578521766825000000000 = (1699273814400060153681 : Int) * 578521766825000000000 := rfl
  have hBridge13 : (q11EdgeS003G032082P06U / q11EdgeS003G032082Y) = q11EdgeS003G032082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082P06LogK : Int := 1
def q11EdgeS003G032082P06LogDown : Rat := ((1046482529103 : Rat) / 1099511627776)
def q11EdgeS003G032082P06LogUp : Rat := ((65405158069 : Rat) / 68719476736)
def q11EdgeS003G032082P06LogY : Rat := ((-53029098673 : Rat) / 2145994156879)
theorem q11EdgeS003G032082P06LogK_exact : logRed q11EdgeS003G032082P06LogArgument = q11EdgeS003G032082P06LogK := by
  have hBridge1 : q11EdgeS003G032082P06LogArgument = N3.frac (3222218930996049753090551145231265337849761) (1692750276922759972597369339463394025000000) := rfl
  have hInt2 : (1692750276922759972597369339463394025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (122687021812979033680342024586063949191841 : Int) * 3222218930996049753090551145231265337849761 + (-233539730970810501318811401378060282486185 : Int) * 1692750276922759972597369339463394025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082P06LogArgument.num = (3222218930996049753090551145231265337849761 : Int) ∧ q11EdgeS003G032082P06LogArgument.den = (1692750276922759972597369339463394025000000 : Nat) := N3.canonical hInt2 (122687021812979033680342024586063949191841) (-233539730970810501318811401378060282486185) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3222218930996049753090551145231265337849761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3222218930996049753090551145231265337849761 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3222218930996049753090551145231265337849761 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1692750276922759972597369339463394025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1692750276922759972597369339463394025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1692750276922759972597369339463394025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3385500553845519945194738678926788050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3222218930996049753090551145231265337849761 : Int) * 1 * (3385500553845519945194738678926788050000000 : Int) = (3222218930996049753090551145231265337849761 : Int) * 1692750276922759972597369339463394025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082P06LogArgument / pow2z (1 : Int)) = N3.frac (3222218930996049753090551145231265337849761) (3385500553845519945194738678926788050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3385500553845519945194738678926788050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3385500553845519945194738678926788049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3222218930996049753090551145231265337849761 : Int) * 3 ≤ (4 : Int) * 3385500553845519945194738678926788050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3875345422393930521507301280013356186450717 rfl
  have hBridge42 : (q11EdgeS003G032082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3385500553845519945194738678926788050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3385500553845519945194738678926788049999999 rfl
  have hInt45 : (2 : Int) * 3385500553845519945194738678926788050000000 ≤ (3222218930996049753090551145231265337849761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2895655685297109368882176077840219913549283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G032082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G032082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3222218930996049753090551145231265337849761 : Int) - (Nat.log2 1692750276922759972597369339463394025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G032082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G032082P06LogDown_exact : rdn (q11EdgeS003G032082P06LogArgument / pow2z q11EdgeS003G032082P06LogK) = q11EdgeS003G032082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G032082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P06LogArgument = N3.frac (3222218930996049753090551145231265337849761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3385500553845519945194738678926788050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3222218930996049753090551145231265337849761 : Int) * 1 * (3385500553845519945194738678926788050000000 : Int) = (3222218930996049753090551145231265337849761 : Int) * 1692750276922759972597369339463394025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P06LogArgument / pow2z q11EdgeS003G032082P06LogK) = N3.frac (3222218930996049753090551145231265337849761) (3385500553845519945194738678926788050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3385500553845519945194738678926788050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046482529103 : Int) * 3385500553845519945194738678926788050000000 ≤ (3222218930996049753090551145231265337849761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2242340433054691845727283246919681692561536 rfl
  have hInt18 : (3222218930996049753090551145231265337849761 : Int) * 1099511627776 < ((1046482529103 : Int)+1) * 3385500553845519945194738678926788050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1143160120790828099467455432007106357438463 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082P06LogArgument / pow2z q11EdgeS003G032082P06LogK)) = N3.frac (1046482529103) 1099511627776 := root129_rdn_cert (1046482529103 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P06LogDown = N3.frac (1046482529103) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046482529103 : Int) * 1099511627776 = (1046482529103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082P06LogArgument / pow2z q11EdgeS003G032082P06LogK)) = q11EdgeS003G032082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P06LogUp_exact : rup (q11EdgeS003G032082P06LogArgument / pow2z q11EdgeS003G032082P06LogK) = q11EdgeS003G032082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G032082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P06LogArgument = N3.frac (3222218930996049753090551145231265337849761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3385500553845519945194738678926788050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3222218930996049753090551145231265337849761 : Int) * 1 * (3385500553845519945194738678926788050000000 : Int) = (3222218930996049753090551145231265337849761 : Int) * 1692750276922759972597369339463394025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P06LogArgument / pow2z q11EdgeS003G032082P06LogK) = N3.frac (3222218930996049753090551145231265337849761) (3385500553845519945194738678926788050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3385500553845519945194738678926788050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046482529104 : Int)-1) * 3385500553845519945194738678926788050000000 < (3222218930996049753090551145231265337849761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2242340433054691845727283246919681692561535 rfl
  have hInt18 : (3222218930996049753090551145231265337849761 : Int) * 1099511627776 ≤ (1046482529104 : Int) * 3385500553845519945194738678926788050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1143160120790828099467455432007106357438464 rfl
  have hBridge19 : (rup (q11EdgeS003G032082P06LogArgument / pow2z q11EdgeS003G032082P06LogK)) = N3.frac (1046482529104) 1099511627776 := root129_rup_cert (1046482529104 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P06LogUp = N3.frac (65405158069) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046482529104 : Int) * 68719476736 = (65405158069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082P06LogArgument / pow2z q11EdgeS003G032082P06LogK)) = q11EdgeS003G032082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P06LogY_exact : logCoordinate q11EdgeS003G032082P06LogDown = q11EdgeS003G032082P06LogY := by
  have hBridge1 : q11EdgeS003G032082P06LogDown = N3.frac (1046482529103) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1046482529103 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-53029098673 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082P06LogDown - (1 : Rat)) = N3.frac (-53029098673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1046482529103 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2145994156879 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082P06LogDown + (1 : Rat)) = N3.frac (2145994156879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53029098673 : Int) * 1099511627776 * (2145994156879 : Int) = (-53029098673 : Int) * 1099511627776 * (2145994156879 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082P06LogDown - (1 : Rat)) / (q11EdgeS003G032082P06LogDown + (1 : Rat))) = N3.frac (-53029098673) (2145994156879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082P06LogDown = ((q11EdgeS003G032082P06LogDown - (1 : Rat)) / (q11EdgeS003G032082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082P06LogDown = N3.frac (-53029098673) (2145994156879) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt23 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53029098673 : Int) * 2145994156879 = (-53029098673 : Int) * 2145994156879 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082P06LogDown = q11EdgeS003G032082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082P06LogH0 : Rat := ((7179215834227002135018185753392425235879522675776905284410635104690892685164284592875732507983768071869489095527162433351932908 : Rat) / 7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465)
def q11EdgeS003G032082P06LogH1 : Rat := ((519719987150532035433481578353085855914408352862373016864869614722726078066277049403236627468275744867 : Rat) / 1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865)
def q11EdgeS003G032082P06LogH2 : Rat := ((67716408294240319355154417032038790932618253743254124529076064741192251020128 : Rat) / 338434360633507106490513974304083721702893300214392558329126638443766438308265)
def q11EdgeS003G032082P06LogH3 : Rat := ((2100659427019155650211054537776903558577381700881455 : Rat) / 14697632197952465240773280674698039667652686091260533)
def q11EdgeS003G032082P06LogH4 : Rat := ((50683508902701547626475412 : Rat) / 455923801214522196239043459)
def q11EdgeS003G032082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P06LogP1 : Rat := ((2812085306070770360929 : Rat) / 4605290921358810063020641)
def q11EdgeS003G032082P06LogP2 : Rat := ((7907823768619138220142523262534020929743041 : Rat) / 21208704470349877692313536327125598366021192050881)
def q11EdgeS003G032082P06LogP3 : Rat := ((22237475022731062041513884288111525610737175236195101162796045089 : Rat) / 97672254151084302017464350448509010592465598907472599806385754240625234721)
def q11EdgeS003G032082P06LogP4 : Rat := ((62533676755537789690223855741560120831831081200928020378305720403643105931762287927681 : Rat) / 449809145310638886053969179484810766230800731657769006301576728962440845038100134023912542892876161)
def q11EdgeS003G032082P06LogP5 : Rat := ((175850033538827103389803623657380986680412919216044056998052060294751330013381350739666328717058803819975649 : Rat) / 2071501973243251034430068782138849879063803236471778745928183247368270726830948615813615318654445587718904957377459999839201)
def q11EdgeS003G032082P06LogP6 : Rat := ((494505295386587848259929109554699052912435823602237496000522627019213836611578101538797702919770620960424800896370274619721017921 : Rat) / 9539869230954004666951447262007954402849726074240452351995626819281960731303096196328156594448203920533557630624147232723858479741632852536343947841)
theorem q11EdgeS003G032082P06LogH6_exact : hsum (q11EdgeS003G032082P06LogY ^ 2) 6 0 = q11EdgeS003G032082P06LogH6 := by
  have hBridge1 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt2 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge6 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge8 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082P06LogH5_exact : hsum (q11EdgeS003G032082P06LogY ^ 2) 5 1 = q11EdgeS003G032082P06LogH5 := by
  have hBridge1 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt2 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge6 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge8 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2812085306070770360929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4605290921358810063020641 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH6)) = q11EdgeS003G032082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P06LogY ^ 2) 5 0 q11EdgeS003G032082P06LogH6 q11EdgeS003G032082P06LogH5 q11EdgeS003G032082P06LogH6_exact hBridge32
theorem q11EdgeS003G032082P06LogH4_exact : hsum (q11EdgeS003G032082P06LogY ^ 2) 4 2 = q11EdgeS003G032082P06LogH4 := by
  have hBridge1 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt2 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge6 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge8 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P06LogH4 = N3.frac (50683508902701547626475412) (455923801214522196239043459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50658200134946910693227051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2812085306070770360929 : Int) * (1 : Int) * (50658200134946910693227051 : Int) = (2812085306070770360929 : Int) * 4605290921358810063020641 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH5) = N3.frac (2812085306070770360929) (50658200134946910693227051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50658200134946910693227051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455923801214522196239043459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50658200134946910693227051 + (2812085306070770360929 : Int) * 9) * (455923801214522196239043459 : Int) = (50683508902701547626475412 : Int) * 9 * 50658200134946910693227051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH5)) = N3.frac (50683508902701547626475412) (455923801214522196239043459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455923801214522196239043459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455923801214522196239043459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50683508902701547626475412 : Int) * 455923801214522196239043459 = (50683508902701547626475412 : Int) * 455923801214522196239043459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH5)) = q11EdgeS003G032082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P06LogY ^ 2) 4 1 q11EdgeS003G032082P06LogH5 q11EdgeS003G032082P06LogH4 q11EdgeS003G032082P06LogH5_exact hBridge32
theorem q11EdgeS003G032082P06LogH3_exact : hsum (q11EdgeS003G032082P06LogY ^ 2) 3 3 = q11EdgeS003G032082P06LogH3 := by
  have hBridge1 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt2 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge6 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge8 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P06LogH3 = N3.frac (2100659427019155650211054537776903558577381700881455) (14697632197952465240773280674698039667652686091260533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P06LogH4 = N3.frac (50683508902701547626475412) (455923801214522196239043459) := rfl
  have hInt19 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (455923801214522196239043459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2099661742564637891539040096385434238236098013037219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2812085306070770360929 : Int) * (50683508902701547626475412 : Int) * (2099661742564637891539040096385434238236098013037219 : Int) = (142526350645394096002063055924188620183383977748 : Int) * 4605290921358810063020641 * 455923801214522196239043459 := rfl
  have hBridge23 : ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH4) = N3.frac (142526350645394096002063055924188620183383977748) (2099661742564637891539040096385434238236098013037219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2099661742564637891539040096385434238236098013037219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14697632197952465240773280674698039667652686091260533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2099661742564637891539040096385434238236098013037219 + (142526350645394096002063055924188620183383977748 : Int) * 7) * (14697632197952465240773280674698039667652686091260533 : Int) = (2100659427019155650211054537776903558577381700881455 : Int) * 7 * 2099661742564637891539040096385434238236098013037219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH4)) = N3.frac (2100659427019155650211054537776903558577381700881455) (14697632197952465240773280674698039667652686091260533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14697632197952465240773280674698039667652686091260533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14697632197952465240773280674698039667652686091260533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2100659427019155650211054537776903558577381700881455 : Int) * 14697632197952465240773280674698039667652686091260533 = (2100659427019155650211054537776903558577381700881455 : Int) * 14697632197952465240773280674698039667652686091260533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH4)) = q11EdgeS003G032082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P06LogY ^ 2) 3 2 q11EdgeS003G032082P06LogH4 q11EdgeS003G032082P06LogH3 q11EdgeS003G032082P06LogH4_exact hBridge32
theorem q11EdgeS003G032082P06LogH2_exact : hsum (q11EdgeS003G032082P06LogY ^ 2) 2 4 = q11EdgeS003G032082P06LogH2 := by
  have hBridge1 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt2 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge6 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge8 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P06LogH2 = N3.frac (67716408294240319355154417032038790932618253743254124529076064741192251020128) (338434360633507106490513974304083721702893300214392558329126638443766438308265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P06LogH3 = N3.frac (2100659427019155650211054537776903558577381700881455) (14697632197952465240773280674698039667652686091260533) := rfl
  have hInt19 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14697632197952465240773280674698039667652686091260533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67686872126701421298102794860816744340578660042878511665825327688753287661653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2812085306070770360929 : Int) * (2100659427019155650211054537776903558577381700881455 : Int) * (67686872126701421298102794860816744340578660042878511665825327688753287661653 : Int) = (5907233507779611410324434244409318407918740075122572650147410487792671695 : Int) * 4605290921358810063020641 * 14697632197952465240773280674698039667652686091260533 := rfl
  have hBridge23 : ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH3) = N3.frac (5907233507779611410324434244409318407918740075122572650147410487792671695) (67686872126701421298102794860816744340578660042878511665825327688753287661653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67686872126701421298102794860816744340578660042878511665825327688753287661653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338434360633507106490513974304083721702893300214392558329126638443766438308265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67686872126701421298102794860816744340578660042878511665825327688753287661653 + (5907233507779611410324434244409318407918740075122572650147410487792671695 : Int) * 5) * (338434360633507106490513974304083721702893300214392558329126638443766438308265 : Int) = (67716408294240319355154417032038790932618253743254124529076064741192251020128 : Int) * 5 * 67686872126701421298102794860816744340578660042878511665825327688753287661653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH3)) = N3.frac (67716408294240319355154417032038790932618253743254124529076064741192251020128) (338434360633507106490513974304083721702893300214392558329126638443766438308265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338434360633507106490513974304083721702893300214392558329126638443766438308265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338434360633507106490513974304083721702893300214392558329126638443766438308265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67716408294240319355154417032038790932618253743254124529076064741192251020128 : Int) * 338434360633507106490513974304083721702893300214392558329126638443766438308265 = (67716408294240319355154417032038790932618253743254124529076064741192251020128 : Int) * 338434360633507106490513974304083721702893300214392558329126638443766438308265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH3)) = q11EdgeS003G032082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P06LogY ^ 2) 2 3 q11EdgeS003G032082P06LogH3 q11EdgeS003G032082P06LogH2 q11EdgeS003G032082P06LogH3_exact hBridge32
theorem q11EdgeS003G032082P06LogH1_exact : hsum (q11EdgeS003G032082P06LogY ^ 2) 1 5 = q11EdgeS003G032082P06LogH1 := by
  have hBridge1 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt2 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge6 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge8 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P06LogH1 = N3.frac (519719987150532035433481578353085855914408352862373016864869614722726078066277049403236627468275744867) (1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P06LogH2 = N3.frac (67716408294240319355154417032038790932618253743254124529076064741192251020128) (338434360633507106490513974304083721702893300214392558329126638443766438308265) := rfl
  have hInt19 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338434360633507106490513974304083721702893300214392558329126638443766438308265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2812085306070770360929 : Int) * (67716408294240319355154417032038790932618253743254124529076064741192251020128 : Int) * (1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865 : Int) = (190424316744122041147176048129420917833507797649814586548492771106902047271394605617640427003778912 : Int) * 4605290921358810063020641 * 338434360633507106490513974304083721702893300214392558329126638443766438308265 := rfl
  have hBridge23 : ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH2) = N3.frac (190424316744122041147176048129420917833507797649814586548492771106902047271394605617640427003778912) (1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865 + (190424316744122041147176048129420917833507797649814586548492771106902047271394605617640427003778912 : Int) * 3) * (1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865 : Int) = (519719987150532035433481578353085855914408352862373016864869614722726078066277049403236627468275744867 : Int) * 3 * 1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH2)) = N3.frac (519719987150532035433481578353085855914408352862373016864869614722726078066277049403236627468275744867) (1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (519719987150532035433481578353085855914408352862373016864869614722726078066277049403236627468275744867 : Int) * 1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865 = (519719987150532035433481578353085855914408352862373016864869614722726078066277049403236627468275744867 : Int) * 1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH2)) = q11EdgeS003G032082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P06LogY ^ 2) 1 4 q11EdgeS003G032082P06LogH2 q11EdgeS003G032082P06LogH1 q11EdgeS003G032082P06LogH2_exact hBridge32
theorem q11EdgeS003G032082P06LogH0_exact : hsum (q11EdgeS003G032082P06LogY ^ 2) 0 6 = q11EdgeS003G032082P06LogH0 := by
  have hBridge1 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt2 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge6 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge8 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P06LogH0 = N3.frac (7179215834227002135018185753392425235879522675776905284410635104690892685164284592875732507983768071869489095527162433351932908) (7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P06LogH1 = N3.frac (519719987150532035433481578353085855914408352862373016864869614722726078066277049403236627468275744867) (1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865) := rfl
  have hInt19 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2812085306070770360929 : Int) * (519719987150532035433481578353085855914408352862373016864869614722726078066277049403236627468275744867 : Int) * (7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465 : Int) = (1461496939137300717997423281310404923444461402191929769480152559834616695047639081555428846114110423483418214263533909101443 : Int) * 4605290921358810063020641 * 1558588688501363740177003206914869304989724535194169606834963365854857528057016964392856961123815897865 := rfl
  have hBridge23 : ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH1) = N3.frac (1461496939137300717997423281310404923444461402191929769480152559834616695047639081555428846114110423483418214263533909101443) (7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465 + (1461496939137300717997423281310404923444461402191929769480152559834616695047639081555428846114110423483418214263533909101443 : Int) * 1) * (7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465 : Int) = (7179215834227002135018185753392425235879522675776905284410635104690892685164284592875732507983768071869489095527162433351932908 : Int) * 1 * 7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH1)) = N3.frac (7179215834227002135018185753392425235879522675776905284410635104690892685164284592875732507983768071869489095527162433351932908) (7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7179215834227002135018185753392425235879522675776905284410635104690892685164284592875732507983768071869489095527162433351932908 : Int) * 7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465 = (7179215834227002135018185753392425235879522675776905284410635104690892685164284592875732507983768071869489095527162433351932908 : Int) * 7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P06LogY ^ 2) * q11EdgeS003G032082P06LogH1)) = q11EdgeS003G032082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P06LogY ^ 2) 0 5 q11EdgeS003G032082P06LogH1 q11EdgeS003G032082P06LogH0 q11EdgeS003G032082P06LogH1_exact hBridge32
theorem q11EdgeS003G032082P06LogP0_exact : (q11EdgeS003G032082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P06LogP0 := by
  have hBridge1 : q11EdgeS003G032082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082P06LogP1_exact : (q11EdgeS003G032082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P06LogP1 := by
  have hBridge1 : q11EdgeS003G032082P06LogP1 = N3.frac (2812085306070770360929) (4605290921358810063020641) := rfl
  have hBridge2 : q11EdgeS003G032082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt4 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge8 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge10 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2812085306070770360929 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 1 * 4605290921358810063020641 := rfl
  have hBridge15 : (q11EdgeS003G032082P06LogP0 * (q11EdgeS003G032082P06LogY ^ 2)) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2812085306070770360929 : Int) * 4605290921358810063020641 = (2812085306070770360929 : Int) * 4605290921358810063020641 := rfl
  have hBridge19 : (q11EdgeS003G032082P06LogP0 * (q11EdgeS003G032082P06LogY ^ 2)) = q11EdgeS003G032082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P06LogY ^ 2) 0 q11EdgeS003G032082P06LogP0 q11EdgeS003G032082P06LogP1 q11EdgeS003G032082P06LogP0_exact hBridge19
theorem q11EdgeS003G032082P06LogP2_exact : (q11EdgeS003G032082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P06LogP2 := by
  have hBridge1 : q11EdgeS003G032082P06LogP2 = N3.frac (7907823768619138220142523262534020929743041) (21208704470349877692313536327125598366021192050881) := rfl
  have hBridge2 : q11EdgeS003G032082P06LogP1 = N3.frac (2812085306070770360929) (4605290921358810063020641) := rfl
  have hBridge3 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt4 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge8 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge10 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge9.trans hBridge8
  have hInt11 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21208704470349877692313536327125598366021192050881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2812085306070770360929 : Int) * (2812085306070770360929 : Int) * (21208704470349877692313536327125598366021192050881 : Int) = (7907823768619138220142523262534020929743041 : Int) * 4605290921358810063020641 * 4605290921358810063020641 := rfl
  have hBridge15 : (q11EdgeS003G032082P06LogP1 * (q11EdgeS003G032082P06LogY ^ 2)) = N3.frac (7907823768619138220142523262534020929743041) (21208704470349877692313536327125598366021192050881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21208704470349877692313536327125598366021192050881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21208704470349877692313536327125598366021192050881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7907823768619138220142523262534020929743041 : Int) * 21208704470349877692313536327125598366021192050881 = (7907823768619138220142523262534020929743041 : Int) * 21208704470349877692313536327125598366021192050881 := rfl
  have hBridge19 : (q11EdgeS003G032082P06LogP1 * (q11EdgeS003G032082P06LogY ^ 2)) = q11EdgeS003G032082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P06LogY ^ 2) 1 q11EdgeS003G032082P06LogP1 q11EdgeS003G032082P06LogP2 q11EdgeS003G032082P06LogP1_exact hBridge19
theorem q11EdgeS003G032082P06LogP3_exact : (q11EdgeS003G032082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P06LogP3 := by
  have hBridge1 : q11EdgeS003G032082P06LogP3 = N3.frac (22237475022731062041513884288111525610737175236195101162796045089) (97672254151084302017464350448509010592465598907472599806385754240625234721) := rfl
  have hBridge2 : q11EdgeS003G032082P06LogP2 = N3.frac (7907823768619138220142523262534020929743041) (21208704470349877692313536327125598366021192050881) := rfl
  have hBridge3 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt4 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge8 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge10 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge9.trans hBridge8
  have hInt11 : (21208704470349877692313536327125598366021192050881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97672254151084302017464350448509010592465598907472599806385754240625234721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7907823768619138220142523262534020929743041 : Int) * (2812085306070770360929 : Int) * (97672254151084302017464350448509010592465598907472599806385754240625234721 : Int) = (22237475022731062041513884288111525610737175236195101162796045089 : Int) * 21208704470349877692313536327125598366021192050881 * 4605290921358810063020641 := rfl
  have hBridge15 : (q11EdgeS003G032082P06LogP2 * (q11EdgeS003G032082P06LogY ^ 2)) = N3.frac (22237475022731062041513884288111525610737175236195101162796045089) (97672254151084302017464350448509010592465598907472599806385754240625234721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97672254151084302017464350448509010592465598907472599806385754240625234721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97672254151084302017464350448509010592465598907472599806385754240625234721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22237475022731062041513884288111525610737175236195101162796045089 : Int) * 97672254151084302017464350448509010592465598907472599806385754240625234721 = (22237475022731062041513884288111525610737175236195101162796045089 : Int) * 97672254151084302017464350448509010592465598907472599806385754240625234721 := rfl
  have hBridge19 : (q11EdgeS003G032082P06LogP2 * (q11EdgeS003G032082P06LogY ^ 2)) = q11EdgeS003G032082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P06LogY ^ 2) 2 q11EdgeS003G032082P06LogP2 q11EdgeS003G032082P06LogP3 q11EdgeS003G032082P06LogP2_exact hBridge19
theorem q11EdgeS003G032082P06LogP4_exact : (q11EdgeS003G032082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P06LogP4 := by
  have hBridge1 : q11EdgeS003G032082P06LogP4 = N3.frac (62533676755537789690223855741560120831831081200928020378305720403643105931762287927681) (449809145310638886053969179484810766230800731657769006301576728962440845038100134023912542892876161) := rfl
  have hBridge2 : q11EdgeS003G032082P06LogP3 = N3.frac (22237475022731062041513884288111525610737175236195101162796045089) (97672254151084302017464350448509010592465598907472599806385754240625234721) := rfl
  have hBridge3 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt4 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge8 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge10 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge9.trans hBridge8
  have hInt11 : (97672254151084302017464350448509010592465598907472599806385754240625234721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (449809145310638886053969179484810766230800731657769006301576728962440845038100134023912542892876161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22237475022731062041513884288111525610737175236195101162796045089 : Int) * (2812085306070770360929 : Int) * (449809145310638886053969179484810766230800731657769006301576728962440845038100134023912542892876161 : Int) = (62533676755537789690223855741560120831831081200928020378305720403643105931762287927681 : Int) * 97672254151084302017464350448509010592465598907472599806385754240625234721 * 4605290921358810063020641 := rfl
  have hBridge15 : (q11EdgeS003G032082P06LogP3 * (q11EdgeS003G032082P06LogY ^ 2)) = N3.frac (62533676755537789690223855741560120831831081200928020378305720403643105931762287927681) (449809145310638886053969179484810766230800731657769006301576728962440845038100134023912542892876161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (449809145310638886053969179484810766230800731657769006301576728962440845038100134023912542892876161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (449809145310638886053969179484810766230800731657769006301576728962440845038100134023912542892876161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62533676755537789690223855741560120831831081200928020378305720403643105931762287927681 : Int) * 449809145310638886053969179484810766230800731657769006301576728962440845038100134023912542892876161 = (62533676755537789690223855741560120831831081200928020378305720403643105931762287927681 : Int) * 449809145310638886053969179484810766230800731657769006301576728962440845038100134023912542892876161 := rfl
  have hBridge19 : (q11EdgeS003G032082P06LogP3 * (q11EdgeS003G032082P06LogY ^ 2)) = q11EdgeS003G032082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P06LogY ^ 2) 3 q11EdgeS003G032082P06LogP3 q11EdgeS003G032082P06LogP4 q11EdgeS003G032082P06LogP3_exact hBridge19
theorem q11EdgeS003G032082P06LogP5_exact : (q11EdgeS003G032082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P06LogP5 := by
  have hBridge1 : q11EdgeS003G032082P06LogP5 = N3.frac (175850033538827103389803623657380986680412919216044056998052060294751330013381350739666328717058803819975649) (2071501973243251034430068782138849879063803236471778745928183247368270726830948615813615318654445587718904957377459999839201) := rfl
  have hBridge2 : q11EdgeS003G032082P06LogP4 = N3.frac (62533676755537789690223855741560120831831081200928020378305720403643105931762287927681) (449809145310638886053969179484810766230800731657769006301576728962440845038100134023912542892876161) := rfl
  have hBridge3 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt4 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge8 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge10 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge9.trans hBridge8
  have hInt11 : (449809145310638886053969179484810766230800731657769006301576728962440845038100134023912542892876161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2071501973243251034430068782138849879063803236471778745928183247368270726830948615813615318654445587718904957377459999839201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62533676755537789690223855741560120831831081200928020378305720403643105931762287927681 : Int) * (2812085306070770360929 : Int) * (2071501973243251034430068782138849879063803236471778745928183247368270726830948615813615318654445587718904957377459999839201 : Int) = (175850033538827103389803623657380986680412919216044056998052060294751330013381350739666328717058803819975649 : Int) * 449809145310638886053969179484810766230800731657769006301576728962440845038100134023912542892876161 * 4605290921358810063020641 := rfl
  have hBridge15 : (q11EdgeS003G032082P06LogP4 * (q11EdgeS003G032082P06LogY ^ 2)) = N3.frac (175850033538827103389803623657380986680412919216044056998052060294751330013381350739666328717058803819975649) (2071501973243251034430068782138849879063803236471778745928183247368270726830948615813615318654445587718904957377459999839201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2071501973243251034430068782138849879063803236471778745928183247368270726830948615813615318654445587718904957377459999839201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2071501973243251034430068782138849879063803236471778745928183247368270726830948615813615318654445587718904957377459999839201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175850033538827103389803623657380986680412919216044056998052060294751330013381350739666328717058803819975649 : Int) * 2071501973243251034430068782138849879063803236471778745928183247368270726830948615813615318654445587718904957377459999839201 = (175850033538827103389803623657380986680412919216044056998052060294751330013381350739666328717058803819975649 : Int) * 2071501973243251034430068782138849879063803236471778745928183247368270726830948615813615318654445587718904957377459999839201 := rfl
  have hBridge19 : (q11EdgeS003G032082P06LogP4 * (q11EdgeS003G032082P06LogY ^ 2)) = q11EdgeS003G032082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P06LogY ^ 2) 4 q11EdgeS003G032082P06LogP4 q11EdgeS003G032082P06LogP5 q11EdgeS003G032082P06LogP4_exact hBridge19
theorem q11EdgeS003G032082P06LogP6_exact : (q11EdgeS003G032082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P06LogP6 := by
  have hBridge1 : q11EdgeS003G032082P06LogP6 = N3.frac (494505295386587848259929109554699052912435823602237496000522627019213836611578101538797702919770620960424800896370274619721017921) (9539869230954004666951447262007954402849726074240452351995626819281960731303096196328156594448203920533557630624147232723858479741632852536343947841) := rfl
  have hBridge2 : q11EdgeS003G032082P06LogP5 = N3.frac (175850033538827103389803623657380986680412919216044056998052060294751330013381350739666328717058803819975649) (2071501973243251034430068782138849879063803236471778745928183247368270726830948615813615318654445587718904957377459999839201) := rfl
  have hBridge3 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hInt4 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge8 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge10 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge9.trans hBridge8
  have hInt11 : (2071501973243251034430068782138849879063803236471778745928183247368270726830948615813615318654445587718904957377459999839201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9539869230954004666951447262007954402849726074240452351995626819281960731303096196328156594448203920533557630624147232723858479741632852536343947841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175850033538827103389803623657380986680412919216044056998052060294751330013381350739666328717058803819975649 : Int) * (2812085306070770360929 : Int) * (9539869230954004666951447262007954402849726074240452351995626819281960731303096196328156594448203920533557630624147232723858479741632852536343947841 : Int) = (494505295386587848259929109554699052912435823602237496000522627019213836611578101538797702919770620960424800896370274619721017921 : Int) * 2071501973243251034430068782138849879063803236471778745928183247368270726830948615813615318654445587718904957377459999839201 * 4605290921358810063020641 := rfl
  have hBridge15 : (q11EdgeS003G032082P06LogP5 * (q11EdgeS003G032082P06LogY ^ 2)) = N3.frac (494505295386587848259929109554699052912435823602237496000522627019213836611578101538797702919770620960424800896370274619721017921) (9539869230954004666951447262007954402849726074240452351995626819281960731303096196328156594448203920533557630624147232723858479741632852536343947841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9539869230954004666951447262007954402849726074240452351995626819281960731303096196328156594448203920533557630624147232723858479741632852536343947841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9539869230954004666951447262007954402849726074240452351995626819281960731303096196328156594448203920533557630624147232723858479741632852536343947841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (494505295386587848259929109554699052912435823602237496000522627019213836611578101538797702919770620960424800896370274619721017921 : Int) * 9539869230954004666951447262007954402849726074240452351995626819281960731303096196328156594448203920533557630624147232723858479741632852536343947841 = (494505295386587848259929109554699052912435823602237496000522627019213836611578101538797702919770620960424800896370274619721017921 : Int) * 9539869230954004666951447262007954402849726074240452351995626819281960731303096196328156594448203920533557630624147232723858479741632852536343947841 := rfl
  have hBridge19 : (q11EdgeS003G032082P06LogP5 * (q11EdgeS003G032082P06LogY ^ 2)) = q11EdgeS003G032082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P06LogY ^ 2) 5 q11EdgeS003G032082P06LogP5 q11EdgeS003G032082P06LogP6 q11EdgeS003G032082P06LogP5_exact hBridge19
def q11EdgeS003G032082P06LogPositive : QI := ⟨((353886416821 : Rat) / 549755813888), ((176943208411 : Rat) / 274877906944)⟩
theorem q11EdgeS003G032082P06LogPositive_exact : logPos q11EdgeS003G032082P06LogArgument q11EdgeS003G032082P06LogK = q11EdgeS003G032082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082P06LogArgument q11EdgeS003G032082P06LogK q11EdgeS003G032082P06LogDown q11EdgeS003G032082P06LogUp q11EdgeS003G032082P06LogY q11EdgeS003G032082P06LogH0 q11EdgeS003G032082P06LogP6 q11EdgeS003G032082P06LogPositive
    q11EdgeS003G032082P06LogDown_exact q11EdgeS003G032082P06LogUp_exact q11EdgeS003G032082P06LogY_exact q11EdgeS003G032082P06LogH0_exact q11EdgeS003G032082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P06LogDown = N3.frac (1046482529103) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082P06LogUp = N3.frac (65405158069) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G032082P06LogY = N3.frac (-53029098673) (2145994156879) := rfl
  have hBridge7 : q11EdgeS003G032082P06LogH0 = N3.frac (7179215834227002135018185753392425235879522675776905284410635104690892685164284592875732507983768071869489095527162433351932908) (7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465) := rfl
  have hBridge8 : q11EdgeS003G032082P06LogP6 = N3.frac (494505295386587848259929109554699052912435823602237496000522627019213836611578101538797702919770620960424800896370274619721017921) (9539869230954004666951447262007954402849726074240452351995626819281960731303096196328156594448203920533557630624147232723858479741632852536343947841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1046482529103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046482529102 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2145994156879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2145994156878 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53029098673 : Int) * 1 < (0 : Int) * 2145994156879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53029098672 rfl
  have hBridge16 : q11EdgeS003G032082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G032082P06LogY) = N3.frac (53029098673) (2145994156879) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53029098673) (2145994156879))
  have hInt18 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53029098673 : Int) * (7179215834227002135018185753392425235879522675776905284410635104690892685164284592875732507983768071869489095527162433351932908 : Int) * (15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735 : Int) = (-380707344867987706898861040966089762324230507913914497261586697617251033366030770891060851993024997365514092824807419629918436313607831084 : Int) * 2145994156879 * 7177754337287864834300188330111114830956078214374713354641154952131058068469236953794177079137653961446005677312898899442831465 := rfl
  have hBridge22 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogH0) = N3.frac (-380707344867987706898861040966089762324230507913914497261586697617251033366030770891060851993024997365514092824807419629918436313607831084) (15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-380707344867987706898861040966089762324230507913914497261586697617251033366030770891060851993024997365514092824807419629918436313607831084 : Int) * (15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735 : Int) = (-761414689735975413797722081932179524648461015827828994523173395234502066732061541782121703986049994731028185649614839259836872627215662168 : Int) * 1 * 15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogH0)) = N3.frac (-761414689735975413797722081932179524648461015827828994523173395234502066732061541782121703986049994731028185649614839259836872627215662168) (15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9539869230954004666951447262007954402849726074240452351995626819281960731303096196328156594448203920533557630624147232723858479741632852536343947841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20472503627017053374083102262261593117334973821625742105436427709140111819746774184841474266511157304681274323357623751227597676860860095133499167052201147348239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53029098673 : Int) * (494505295386587848259929109554699052912435823602237496000522627019213836611578101538797702919770620960424800896370274619721017921 : Int) * (20472503627017053374083102262261593117334973821625742105436427709140111819746774184841474266511157304681274323357623751227597676860860095133499167052201147348239 : Int) = (26223170103376378686158532102561163167713207318583074478992157247771066408562275120746916525918256461436848794729998140353293411064710318833 : Int) * 2145994156879 * 9539869230954004666951447262007954402849726074240452351995626819281960731303096196328156594448203920533557630624147232723858479741632852536343947841 := rfl
  have hBridge32 : ((-q11EdgeS003G032082P06LogY) * q11EdgeS003G032082P06LogP6) = N3.frac (26223170103376378686158532102561163167713207318583074478992157247771066408562275120746916525918256461436848794729998140353293411064710318833) (20472503627017053374083102262261593117334973821625742105436427709140111819746774184841474266511157304681274323357623751227597676860860095133499167052201147348239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2145994156879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53029098673 : Int) * (-53029098673 : Int) * (4605290921358810063020641 : Int) = (2812085306070770360929 : Int) * 2145994156879 * 2145994156879 := rfl
  have hBridge37 : (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) = N3.frac (2812085306070770360929) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G032082P06LogY ^ 2) = (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogY) := pow_two q11EdgeS003G032082P06LogY
  have hBridge39 : (q11EdgeS003G032082P06LogY ^ 2) = N3.frac (2812085306070770360929) (4605290921358810063020641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4605290921358810063020641 - (2812085306070770360929 : Int) * 1) * (4605290921358810063020641 : Int) = (4602478836052739292659712 : Int) * 1 * 4605290921358810063020641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G032082P06LogY ^ 2)) = N3.frac (4602478836052739292659712) (4605290921358810063020641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20472503627017053374083102262261593117334973821625742105436427709140111819746774184841474266511157304681274323357623751227597676860860095133499167052201147348239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4605290921358810063020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20460002695455702888265631756439466344323121548201174055210074946943549156443781459161264436831304390011385712548563279653538617197647417213466095747500708200448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4602478836052739292659712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (26223170103376378686158532102561163167713207318583074478992157247771066408562275120746916525918256461436848794729998140353293411064710318833 : Int) * 4605290921358810063020641 * (20460002695455702888265631756439466344323121548201174055210074946943549156443781459161264436831304390011385712548563279653538617197647417213466095747500708200448 : Int) = (26223170103376378686158532102561163167713207318583074478992157247771066408562275120746916525918256461436848794729998140353293411064710318833 : Int) * 20472503627017053374083102262261593117334973821625742105436427709140111819746774184841474266511157304681274323357623751227597676860860095133499167052201147348239 * (4602478836052739292659712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G032082P06LogY) * q11EdgeS003G032082P06LogP6) / ((1 : Rat) - (q11EdgeS003G032082P06LogY ^ 2))) = N3.frac (26223170103376378686158532102561163167713207318583074478992157247771066408562275120746916525918256461436848794729998140353293411064710318833) (20460002695455702888265631756439466344323121548201174055210074946943549156443781459161264436831304390011385712548563279653538617197647417213466095747500708200448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20460002695455702888265631756439466344323121548201174055210074946943549156443781459161264436831304390011385712548563279653538617197647417213466095747500708200448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10230001347727851444132815878219733172161560774100587027605037473471774578221890729580632218415652195005692856274281639826769308598823708606733047873750354100224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (26223170103376378686158532102561163167713207318583074478992157247771066408562275120746916525918256461436848794729998140353293411064710318833 : Int) * (10230001347727851444132815878219733172161560774100587027605037473471774578221890729580632218415652195005692856274281639826769308598823708606733047873750354100224 : Int) = (26223170103376378686158532102561163167713207318583074478992157247771066408562275120746916525918256461436848794729998140353293411064710318833 : Int) * 1 * 20460002695455702888265631756439466344323121548201174055210074946943549156443781459161264436831304390011385712548563279653538617197647417213466095747500708200448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G032082P06LogY) * q11EdgeS003G032082P06LogP6) / ((1 : Rat) - (q11EdgeS003G032082P06LogY ^ 2)))) = N3.frac (26223170103376378686158532102561163167713207318583074478992157247771066408562275120746916525918256461436848794729998140353293411064710318833) (10230001347727851444132815878219733172161560774100587027605037473471774578221890729580632218415652195005692856274281639826769308598823708606733047873750354100224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G032082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G032082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G032082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G032082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((65405158069 : Int) * 1099511627776 - (1046482529103 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G032082P06LogUp - q11EdgeS003G032082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046482529103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1046482529103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1046482529103 : Int) = (1 : Int) * 1099511627776 * (1046482529103 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G032082P06LogUp - q11EdgeS003G032082P06LogDown) / q11EdgeS003G032082P06LogDown) = N3.frac (1) (1046482529103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10230001347727851444132815878219733172161560774100587027605037473471774578221890729580632218415652195005692856274281639826769308598823708606733047873750354100224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (358050047170474800544648555737690661025654627093520545966176311571512110237766175535322127644547826825199249969599857393936925800958829801235656675581262393507840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-761414689735975413797722081932179524648461015827828994523173395234502066732061541782121703986049994731028185649614839259836872627215662168 : Int) * 10230001347727851444132815878219733172161560774100587027605037473471774578221890729580632218415652195005692856274281639826769308598823708606733047873750354100224 - (26223170103376378686158532102561163167713207318583074478992157247771066408562275120746916525918256461436848794729998140353293411064710318833 : Int) * 15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735) * (358050047170474800544648555737690661025654627093520545966176311571512110237766175535322127644547826825199249969599857393936925800958829801235656675581262393507840 : Int) = (-17698964621058029000805425525087430605269458399251975905563454538307436814973556355140039711340140441174089882198019684797473668349510077698147659875634578210547 : Int) * 15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735 * 10230001347727851444132815878219733172161560774100587027605037473471774578221890729580632218415652195005692856274281639826769308598823708606733047873750354100224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P06LogY) * q11EdgeS003G032082P06LogP6) / ((1 : Rat) - (q11EdgeS003G032082P06LogY ^ 2))))) = N3.frac (-17698964621058029000805425525087430605269458399251975905563454538307436814973556355140039711340140441174089882198019684797473668349510077698147659875634578210547) (358050047170474800544648555737690661025654627093520545966176311571512110237766175535322127644547826825199249969599857393936925800958829801235656675581262393507840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G032082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (358050047170474800544648555737690661025654627093520545966176311571512110237766175535322127644547826825199249969599857393936925800958829801235656675581262393507840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (34146313397452812246765952657479349234166586598732046696298247487212382339264504960567677273230345423240590092620836009401028232665904026149335544164777984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17698964621058029000805425525087430605269458399251975905563454538307436814973556355140039711340140441174089882198019684797473668349510077698147659875634578210547 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 358050047170474800544648555737690661025654627093520545966176311571512110237766175535322127644547826825199249969599857393936925800958829801235656675581262393507840) * (34146313397452812246765952657479349234166586598732046696298247487212382339264504960567677273230345423240590092620836009401028232665904026149335544164777984000000000000000000000 : Int) = (21980516059352112074606241465887095114046318235551341013508905860630504296442922955150802426920024154141829057410844229995343736704009177449032858713420171435450950923100803453 : Int) * 358050047170474800544648555737690661025654627093520545966176311571512110237766175535322127644547826825199249969599857393936925800958829801235656675581262393507840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P06LogY) * q11EdgeS003G032082P06LogP6) / ((1 : Rat) - (q11EdgeS003G032082P06LogY ^ 2))))) + ((q11EdgeS003G032082P06LogK : Rat) * L2.lo)) = N3.frac (21980516059352112074606241465887095114046318235551341013508905860630504296442922955150802426920024154141829057410844229995343736704009177449032858713420171435450950923100803453) (34146313397452812246765952657479349234166586598732046696298247487212382339264504960567677273230345423240590092620836009401028232665904026149335544164777984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10230001347727851444132815878219733172161560774100587027605037473471774578221890729580632218415652195005692856274281639826769308598823708606733047873750354100224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (358050047170474800544648555737690661025654627093520545966176311571512110237766175535322127644547826825199249969599857393936925800958829801235656675581262393507840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-761414689735975413797722081932179524648461015827828994523173395234502066732061541782121703986049994731028185649614839259836872627215662168 : Int) * 10230001347727851444132815878219733172161560774100587027605037473471774578221890729580632218415652195005692856274281639826769308598823708606733047873750354100224 + (26223170103376378686158532102561163167713207318583074478992157247771066408562275120746916525918256461436848794729998140353293411064710318833 : Int) * 15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735) * (358050047170474800544648555737690661025654627093520545966176311571512110237766175535322127644547826825199249969599857393936925800958829801235656675581262393507840 : Int) = (-17698964621058028998969803617851084097238361152072694483823530026006621601444105347796065062740781182721805725383741732496894252718410207873417121101104855892237 : Int) * 15403418867332656886602145695467716800044341677137442803670447043093285563954830410806005321043636573375375325167341811981186112593167397735 * 10230001347727851444132815878219733172161560774100587027605037473471774578221890729580632218415652195005692856274281639826769308598823708606733047873750354100224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P06LogY) * q11EdgeS003G032082P06LogP6) / ((1 : Rat) - (q11EdgeS003G032082P06LogY ^ 2))))) = N3.frac (-17698964621058028998969803617851084097238361152072694483823530026006621601444105347796065062740781182721805725383741732496894252718410207873417121101104855892237) (358050047170474800544648555737690661025654627093520545966176311571512110237766175535322127644547826825199249969599857393936925800958829801235656675581262393507840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (358050047170474800544648555737690661025654627093520545966176311571512110237766175535322127644547826825199249969599857393936925800958829801235656675581262393507840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046482529103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (119350015723491600181549518579230220341884875697840181988725437190504036745922058511774042548182608941733083323199952464645641933652943267078552225193754131169280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17698964621058028998969803617851084097238361152072694483823530026006621601444105347796065062740781182721805725383741732496894252718410207873417121101104855892237 : Int) * 1046482529103 + (1 : Int) * 358050047170474800544648555737690661025654627093520545966176311571512110237766175535322127644547826825199249969599857393936925800958829801235656675581262393507840) * (119350015723491600181549518579230220341884875697840181988725437190504036745922058511774042548182608941733083323199952464645641933652943267078552225193754131169280 : Int) = (-5899654873571960924558039052652914756592463677731470982645501876809333190947246533920978066454850712821768195896139326411761455988383070758179315801787383846319 : Int) * 358050047170474800544648555737690661025654627093520545966176311571512110237766175535322127644547826825199249969599857393936925800958829801235656675581262393507840 * 1046482529103 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P06LogY) * q11EdgeS003G032082P06LogP6) / ((1 : Rat) - (q11EdgeS003G032082P06LogY ^ 2))))) + ((q11EdgeS003G032082P06LogUp - q11EdgeS003G032082P06LogDown) / q11EdgeS003G032082P06LogDown)) = N3.frac (-5899654873571960924558039052652914756592463677731470982645501876809333190947246533920978066454850712821768195896139326411761455988383070758179315801787383846319) (119350015723491600181549518579230220341884875697840181988725437190504036745922058511774042548182608941733083323199952464645641933652943267078552225193754131169280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G032082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (119350015723491600181549518579230220341884875697840181988725437190504036745922058511774042548182608941733083323199952464645641933652943267078552225193754131169280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11382104465817604082255317552493116411388862199577348898766082495737460779754834986855892424410115141080196697540278669800342744221968008716445181388259328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5899654873571960924558039052652914756592463677731470982645501876809333190947246533920978066454850712821768195896139326411761455988383070758179315801787383846319 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 119350015723491600181549518579230220341884875697840181988725437190504036745922058511774042548182608941733083323199952464645641933652943267078552225193754131169280) * (11382104465817604082255317552493116411388862199577348898766082495737460779754834986855892424410115141080196697540278669800342744221968008716445181388259328000000000000000000000 : Int) = (7326838686461580560522476861560803337068527152487757465504447563557239358252440671003681681261516156284915061924949758068827441245250447443183817127674864238224659596347641729 : Int) * 119350015723491600181549518579230220341884875697840181988725437190504036745922058511774042548182608941733083323199952464645641933652943267078552225193754131169280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P06LogY) * q11EdgeS003G032082P06LogP6) / ((1 : Rat) - (q11EdgeS003G032082P06LogY ^ 2))))) + ((q11EdgeS003G032082P06LogUp - q11EdgeS003G032082P06LogDown) / q11EdgeS003G032082P06LogDown)) + ((q11EdgeS003G032082P06LogK : Rat) * L2.hi)) = N3.frac (7326838686461580560522476861560803337068527152487757465504447563557239358252440671003681681261516156284915061924949758068827441245250447443183817127674864238224659596347641729) (11382104465817604082255317552493116411388862199577348898766082495737460779754834986855892424410115141080196697540278669800342744221968008716445181388259328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (34146313397452812246765952657479349234166586598732046696298247487212382339264504960567677273230345423240590092620836009401028232665904026149335544164777984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (707772833642 : Int) * 34146313397452812246765952657479349234166586598732046696298247487212382339264504960567677273230345423240590092620836009401028232665904026149335544164777984000000000000000000000 ≤ (21980516059352112074606241465887095114046318235551341013508905860630504296442922955150802426920024154141829057410844229995343736704009177449032858713420171435450950923100803453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31784666218554045655049072112996125771403656069571472311677964930964591001864603387001588700261747117292758651800613461681327336897265811928285885729515834065654205941471510528 rfl
  have hInt115 : (21980516059352112074606241465887095114046318235551341013508905860630504296442922955150802426920024154141829057410844229995343736704009177449032858713420171435450950923100803453 : Int) * 1099511627776 < ((707772833642 : Int)+1) * 34146313397452812246765952657479349234166586598732046696298247487212382339264504960567677273230345423240590092620836009401028232665904026149335544164777984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2361647178898766591716880544483223462762930529160574384620282556247791337399901573566088572968598305947831440820222547719700895768638214221049658435262149934345794058528489471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P06LogY) * q11EdgeS003G032082P06LogP6) / ((1 : Rat) - (q11EdgeS003G032082P06LogY ^ 2))))) + ((q11EdgeS003G032082P06LogK : Rat) * L2.lo))) = N3.frac (707772833642) 1099511627776 := root129_rdn_cert (707772833642 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11382104465817604082255317552493116411388862199577348898766082495737460779754834986855892424410115141080196697540278669800342744221968008716445181388259328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((707772833644 : Int)-1) * 11382104465817604082255317552493116411388862199577348898766082495737460779754834986855892424410115141080196697540278669800342744221968008716445181388259328000000000000000000000 < (7326838686461580560522476861560803337068527152487757465504447563557239358252440671003681681261516156284915061924949758068827441245250447443183817127674864238224659596347641729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11171661694896460757166279397866773326158351771355555348053378668338775423252088536477649988320240041107706188814537036625256997714846720989469646763233809163694661831653064703 rfl
  have hInt119 : (7326838686461580560522476861560803337068527152487757465504447563557239358252440671003681681261516156284915061924949758068827441245250447443183817127674864238224659596347641729 : Int) * 1099511627776 ≤ (707772833644 : Int) * 11382104465817604082255317552493116411388862199577348898766082495737460779754834986855892424410115141080196697540278669800342744221968008716445181388259328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210442770921143325089038154626343085230510428221793550712703827398685356502746450378242436089875099972490508725741633175085746507121287726975534625025518836305338168346935296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P06LogY) * q11EdgeS003G032082P06LogP6) / ((1 : Rat) - (q11EdgeS003G032082P06LogY ^ 2))))) + ((q11EdgeS003G032082P06LogUp - q11EdgeS003G032082P06LogDown) / q11EdgeS003G032082P06LogDown)) + ((q11EdgeS003G032082P06LogK : Rat) * L2.hi))) = N3.frac (707772833644) 1099511627776 := root129_rup_cert (707772833644 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G032082P06LogPositive.lo = N3.frac (353886416821) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G032082P06LogPositive.hi = N3.frac (176943208411) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (707772833642 : Int) * 549755813888 = (353886416821 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P06LogY) * q11EdgeS003G032082P06LogP6) / ((1 : Rat) - (q11EdgeS003G032082P06LogY ^ 2))))) + ((q11EdgeS003G032082P06LogK : Rat) * L2.lo))) = q11EdgeS003G032082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (707772833644 : Int) * 274877906944 = (176943208411 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G032082P06LogY * q11EdgeS003G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P06LogY) * q11EdgeS003G032082P06LogP6) / ((1 : Rat) - (q11EdgeS003G032082P06LogY ^ 2))))) + ((q11EdgeS003G032082P06LogUp - q11EdgeS003G032082P06LogDown) / q11EdgeS003G032082P06LogDown)) + ((q11EdgeS003G032082P06LogK : Rat) * L2.hi))) = q11EdgeS003G032082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G032082P06LogValue : QI := ⟨((353886416821 : Rat) / 549755813888), ((176943208411 : Rat) / 274877906944)⟩
theorem q11EdgeS003G032082P06LogValue_exact : logI q11EdgeS003G032082P06LogArgument = q11EdgeS003G032082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082P06LogArgument q11EdgeS003G032082P06LogK q11EdgeS003G032082P06LogPositive q11EdgeS003G032082P06LogValue q11EdgeS003G032082P06LogK_exact q11EdgeS003G032082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P06LogArgument = N3.frac (3222218930996049753090551145231265337849761) (1692750276922759972597369339463394025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt7 : (0 : Int) * 1692750276922759972597369339463394025000000 < (3222218930996049753090551145231265337849761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3222218930996049753090551145231265337849760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P06LogPositive.lo = N3.frac (353886416821) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G032082P06LogPositive.hi = N3.frac (176943208411) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G032082P06LogValue.lo = N3.frac (353886416821) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G032082P06LogValue.hi = N3.frac (176943208411) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (353886416821 : Int) * 549755813888 = (353886416821 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G032082P06LogPositive.lo = q11EdgeS003G032082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (176943208411 : Int) * 274877906944 = (176943208411 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G032082P06LogPositive.hi = q11EdgeS003G032082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082P06AtanMagnitude : Rat := ((1699273814400060153681 : Rat) / 578521766825000000000)
def q11EdgeS003G032082P06AtanReduced : Rat := ((578521766825000000000 : Rat) / 1699273814400060153681)
def q11EdgeS003G032082P06AtanRatio : Rat := ((614813252899939846319 : Rat) / 7375617024425240614724)
def q11EdgeS003G032082P06AtanDown : Rat := ((11456572349 : Rat) / 137438953472)
def q11EdgeS003G032082P06AtanUp : Rat := ((91652578793 : Rat) / 1099511627776)
def q11EdgeS003G032082P06AtanIndex : Nat := 1
theorem q11EdgeS003G032082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082P06AtanArgument = q11EdgeS003G032082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082P06AtanArgument = N3.frac (1699273814400060153681) (578521766825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (0 : Int) * 578521766825000000000 ≤ (1699273814400060153681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1699273814400060153681 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082P06AtanMagnitude = N3.frac (1699273814400060153681) (578521766825000000000) := rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1699273814400060153681 : Int) * 578521766825000000000 = (1699273814400060153681 : Int) * 578521766825000000000 := rfl
  have hBridge11 : q11EdgeS003G032082P06AtanArgument = q11EdgeS003G032082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082P06AtanMagnitude = q11EdgeS003G032082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G032082P06AtanMagnitude = N3.frac (1699273814400060153681) (578521766825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (1 : Int) * 578521766825000000000 < (1699273814400060153681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120752047575060153680 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1699273814400060153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1699273814400060153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 578521766825000000000 * (1699273814400060153681 : Int) = (578521766825000000000 : Int) * 1 * (1699273814400060153681 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082P06AtanMagnitude) = N3.frac (578521766825000000000) (1699273814400060153681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082P06AtanReduced = N3.frac (578521766825000000000) (1699273814400060153681) := rfl
  have hInt14 : (1699273814400060153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1699273814400060153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (578521766825000000000 : Int) * 1699273814400060153681 = (578521766825000000000 : Int) * 1699273814400060153681 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082P06AtanMagnitude) = q11EdgeS003G032082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082P06AtanIndex_exact : atIdx q11EdgeS003G032082P06AtanReduced = q11EdgeS003G032082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G032082P06AtanReduced = N3.frac (578521766825000000000) (1699273814400060153681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1699273814400060153681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1699273814400060153680 rfl
  have hInt12 : (1 : Int) * 1699273814400060153681 ≤ (578521766825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2928900320199939846319 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1699273814400060153681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1699273814400060153680 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (578521766825000000000 : Int) * 8 < (3 : Int) * 1699273814400060153681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469647308600180461042 rfl
  have hBridge25 : q11EdgeS003G032082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G032082P06AtanIndex]
theorem q11EdgeS003G032082P06AtanRatio_exact : (q11EdgeS003G032082P06AtanReduced - (q11EdgeS003G032082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082P06AtanReduced * ((q11EdgeS003G032082P06AtanIndex : Rat) / 4)) = q11EdgeS003G032082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G032082P06AtanReduced = N3.frac (578521766825000000000) (1699273814400060153681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G032082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G032082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G032082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1699273814400060153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6797095257600240614724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((578521766825000000000 : Int) * 4 - (1 : Int) * 1699273814400060153681) * (6797095257600240614724 : Int) = (614813252899939846319 : Int) * 1699273814400060153681 * 4 := rfl
  have hBridge16 : (q11EdgeS003G032082P06AtanReduced - ((q11EdgeS003G032082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (614813252899939846319) (6797095257600240614724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1699273814400060153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1699273814400060153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578521766825000000000 : Int) * (1 : Int) * (1699273814400060153681 : Int) = (144630441706250000000 : Int) * 1699273814400060153681 * 4 := rfl
  have hBridge22 : (q11EdgeS003G032082P06AtanReduced * ((q11EdgeS003G032082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (144630441706250000000) (1699273814400060153681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1699273814400060153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1699273814400060153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1699273814400060153681 + (144630441706250000000 : Int) * 1) * (1699273814400060153681 : Int) = (1843904256106310153681 : Int) * 1 * 1699273814400060153681 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082P06AtanReduced * ((q11EdgeS003G032082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1843904256106310153681) (1699273814400060153681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6797095257600240614724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1699273814400060153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7375617024425240614724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1843904256106310153681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (614813252899939846319 : Int) * 1699273814400060153681 * (7375617024425240614724 : Int) = (614813252899939846319 : Int) * 6797095257600240614724 * (1843904256106310153681 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082P06AtanReduced - ((q11EdgeS003G032082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P06AtanReduced * ((q11EdgeS003G032082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (614813252899939846319) (7375617024425240614724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082P06AtanRatio = N3.frac (614813252899939846319) (7375617024425240614724) := rfl
  have hInt35 : (7375617024425240614724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7375617024425240614724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (614813252899939846319 : Int) * 7375617024425240614724 = (614813252899939846319 : Int) * 7375617024425240614724 := rfl
  have hBridge38 : ((q11EdgeS003G032082P06AtanReduced - ((q11EdgeS003G032082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P06AtanReduced * ((q11EdgeS003G032082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082P06AtanDown_exact : rdn q11EdgeS003G032082P06AtanRatio = q11EdgeS003G032082P06AtanDown := by
  have hBridge1 : q11EdgeS003G032082P06AtanRatio = N3.frac (614813252899939846319) (7375617024425240614724) := rfl
  have hInt2 : 0 < (7375617024425240614724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91652578792 : Int) * 7375617024425240614724 ≤ (614813252899939846319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3519458924137046423136 rfl
  have hInt4 : (614813252899939846319 : Int) * 1099511627776 < ((91652578792 : Int)+1) * 7375617024425240614724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3856158100288194191587 rfl
  have hBridge5 : (rdn q11EdgeS003G032082P06AtanRatio) = N3.frac (91652578792) 1099511627776 := root129_rdn_cert (91652578792 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91652578792 : Int) * 137438953472 = (11456572349 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082P06AtanRatio) = q11EdgeS003G032082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082P06AtanUp_exact : rup q11EdgeS003G032082P06AtanRatio = q11EdgeS003G032082P06AtanUp := by
  have hBridge1 : q11EdgeS003G032082P06AtanRatio = N3.frac (614813252899939846319) (7375617024425240614724) := rfl
  have hInt2 : 0 < (7375617024425240614724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91652578793 : Int)-1) * 7375617024425240614724 < (614813252899939846319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3519458924137046423135 rfl
  have hInt4 : (614813252899939846319 : Int) * 1099511627776 ≤ (91652578793 : Int) * 7375617024425240614724 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3856158100288194191588 rfl
  have hBridge5 : (rup q11EdgeS003G032082P06AtanRatio) = N3.frac (91652578793) 1099511627776 := root129_rup_cert (91652578793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P06AtanUp = N3.frac (91652578793) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91652578793 : Int) * 1099511627776 = (91652578793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082P06AtanRatio) = q11EdgeS003G032082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082P06AtanH0 : Rat := ((8313784350371561640896578984199111035506828962542918839891769402200098312966997096400438508649551436167262867663757 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS003G032082P06AtanH1 : Rat := ((146438502762553420641689609105930970475296818646832901275560347123962439165747653134366047003 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS003G032082P06AtanH2 : Rat := ((4647753169535218824105889285341475041676249659819340038431050628740477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G032082P06AtanH3 : Rat := ((35134559617106329062511998462101843648802253039 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G032082P06AtanH4 : Rat := ((206602847796373547002415 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G032082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P06AtanP1 : Rat := ((131253049987871377801 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G032082P06AtanP2 : Rat := ((17227363131118662688314189576446075595601 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G032082P06AtanP3 : Rat := ((2261143954207930210860116780202075084869619553054761564653401 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G032082P06AtanP4 : Rat := ((296782040451426613604392508940421207954055127097859795651666634747342786890551201 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G032082P06AtanP5 : Rat := ((38953547990873562642664321388600921440809896668529798265069114630894312557340614831069784520205289001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G032082P06AtanP6 : Rat := ((5112771981651074394323831367164070579017637766590513060902203100173793800822715134947338139675309184062794617785260866801 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G032082P06AtanH6_exact : hsum (-q11EdgeS003G032082P06AtanDown ^ 2) 6 0 = q11EdgeS003G032082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11456572349 : Int) * (11456572349 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06AtanDown ^ 2) = (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) := pow_two q11EdgeS003G032082P06AtanDown
  have hBridge8 : (q11EdgeS003G032082P06AtanDown ^ 2) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P06AtanDown ^ 2)) = N3.frac (-131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082P06AtanH5_exact : hsum (-q11EdgeS003G032082P06AtanDown ^ 2) 5 1 = q11EdgeS003G032082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11456572349 : Int) * (11456572349 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06AtanDown ^ 2) = (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) := pow_two q11EdgeS003G032082P06AtanDown
  have hBridge8 : (q11EdgeS003G032082P06AtanDown ^ 2) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P06AtanDown ^ 2)) = N3.frac (-131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-131253049987871377801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH6)) = q11EdgeS003G032082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P06AtanDown ^ 2) 5 0 q11EdgeS003G032082P06AtanH6 q11EdgeS003G032082P06AtanH5 q11EdgeS003G032082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c3d98d61b1d1433b : q11EdgeS003G032082P06AtanH4 = N3.frac (206602847796373547002415) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanH4_exact : hsum (-q11EdgeS003G032082P06AtanDown ^ 2) 4 2 = q11EdgeS003G032082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11456572349 : Int) * (11456572349 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06AtanDown ^ 2) = (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) := pow_two q11EdgeS003G032082P06AtanDown
  have hBridge8 : (q11EdgeS003G032082P06AtanDown ^ 2) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P06AtanDown ^ 2)) = N3.frac (-131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P06AtanH4 = N3.frac (206602847796373547002415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c3d98d61b1d1433b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-131253049987871377801 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-131253049987871377801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH5) = N3.frac (-131253049987871377801) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-131253049987871377801 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206602847796373547002415 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH5)) = N3.frac (206602847796373547002415) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206602847796373547002415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206602847796373547002415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH5)) = q11EdgeS003G032082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P06AtanDown ^ 2) 4 1 q11EdgeS003G032082P06AtanH5 q11EdgeS003G032082P06AtanH4 q11EdgeS003G032082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ad4cd531d572fd85 : q11EdgeS003G032082P06AtanH3 = N3.frac (35134559617106329062511998462101843648802253039) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanH3_exact : hsum (-q11EdgeS003G032082P06AtanDown ^ 2) 3 3 = q11EdgeS003G032082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11456572349 : Int) * (11456572349 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06AtanDown ^ 2) = (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) := pow_two q11EdgeS003G032082P06AtanDown
  have hBridge8 : (q11EdgeS003G032082P06AtanDown ^ 2) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P06AtanDown ^ 2)) = N3.frac (-131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P06AtanH3 = N3.frac (35134559617106329062511998462101843648802253039) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ad4cd531d572fd85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P06AtanH4 = N3.frac (206602847796373547002415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c3d98d61b1d1433b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-131253049987871377801 : Int) * (206602847796373547002415 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-27117253909453999097225611681880139524389415 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH4) = N3.frac (-27117253909453999097225611681880139524389415) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-27117253909453999097225611681880139524389415 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35134559617106329062511998462101843648802253039 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH4)) = N3.frac (35134559617106329062511998462101843648802253039) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35134559617106329062511998462101843648802253039 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35134559617106329062511998462101843648802253039 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH4)) = q11EdgeS003G032082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P06AtanDown ^ 2) 3 2 q11EdgeS003G032082P06AtanH4 q11EdgeS003G032082P06AtanH3 q11EdgeS003G032082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_06d7b25747bb07d3 : q11EdgeS003G032082P06AtanH2 = N3.frac (4647753169535218824105889285341475041676249659819340038431050628740477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanH2_exact : hsum (-q11EdgeS003G032082P06AtanDown ^ 2) 2 4 = q11EdgeS003G032082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11456572349 : Int) * (11456572349 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06AtanDown ^ 2) = (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) := pow_two q11EdgeS003G032082P06AtanDown
  have hBridge8 : (q11EdgeS003G032082P06AtanDown ^ 2) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P06AtanDown ^ 2)) = N3.frac (-131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P06AtanH2 = N3.frac (4647753169535218824105889285341475041676249659819340038431050628740477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_06d7b25747bb07d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P06AtanH3 = N3.frac (35134559617106329062511998462101843648802253039) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ad4cd531d572fd85
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-131253049987871377801 : Int) * (35134559617106329062511998462101843648802253039 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-4611518109725904064034215696935194506277122277162828784029969387239 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH3) = N3.frac (-4611518109725904064034215696935194506277122277162828784029969387239) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-4611518109725904064034215696935194506277122277162828784029969387239 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4647753169535218824105889285341475041676249659819340038431050628740477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH3)) = N3.frac (4647753169535218824105889285341475041676249659819340038431050628740477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4647753169535218824105889285341475041676249659819340038431050628740477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4647753169535218824105889285341475041676249659819340038431050628740477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH3)) = q11EdgeS003G032082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P06AtanDown ^ 2) 2 3 q11EdgeS003G032082P06AtanH3 q11EdgeS003G032082P06AtanH2 q11EdgeS003G032082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_21a7f35dc9aaa013 : q11EdgeS003G032082P06AtanH1 = N3.frac (146438502762553420641689609105930970475296818646832901275560347123962439165747653134366047003) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanH1_exact : hsum (-q11EdgeS003G032082P06AtanDown ^ 2) 1 5 = q11EdgeS003G032082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11456572349 : Int) * (11456572349 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06AtanDown ^ 2) = (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) := pow_two q11EdgeS003G032082P06AtanDown
  have hBridge8 : (q11EdgeS003G032082P06AtanDown ^ 2) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P06AtanDown ^ 2)) = N3.frac (-131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P06AtanH1 = N3.frac (146438502762553420641689609105930970475296818646832901275560347123962439165747653134366047003) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_21a7f35dc9aaa013
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P06AtanH2 = N3.frac (4647753169535218824105889285341475041676249659819340038431050628740477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_06d7b25747bb07d3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-131253049987871377801 : Int) * (4647753169535218824105889285341475041676249659819340038431050628740477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-610031779092293710813814026121015525606056020926871817236041563806960910918215343247951077 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH2) = N3.frac (-610031779092293710813814026121015525606056020926871817236041563806960910918215343247951077) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-610031779092293710813814026121015525606056020926871817236041563806960910918215343247951077 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146438502762553420641689609105930970475296818646832901275560347123962439165747653134366047003 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH2)) = N3.frac (146438502762553420641689609105930970475296818646832901275560347123962439165747653134366047003) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146438502762553420641689609105930970475296818646832901275560347123962439165747653134366047003 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146438502762553420641689609105930970475296818646832901275560347123962439165747653134366047003 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH2)) = q11EdgeS003G032082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P06AtanDown ^ 2) 1 4 q11EdgeS003G032082P06AtanH2 q11EdgeS003G032082P06AtanH1 q11EdgeS003G032082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1ae1f09d89341d8a : q11EdgeS003G032082P06AtanH0 = N3.frac (8313784350371561640896578984199111035506828962542918839891769402200098312966997096400438508649551436167262867663757) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanH0_exact : hsum (-q11EdgeS003G032082P06AtanDown ^ 2) 0 6 = q11EdgeS003G032082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11456572349 : Int) * (11456572349 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P06AtanDown ^ 2) = (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) := pow_two q11EdgeS003G032082P06AtanDown
  have hBridge8 : (q11EdgeS003G032082P06AtanDown ^ 2) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P06AtanDown ^ 2)) = N3.frac (-131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P06AtanH0 = N3.frac (8313784350371561640896578984199111035506828962542918839891769402200098312966997096400438508649551436167262867663757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1ae1f09d89341d8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P06AtanH1 = N3.frac (146438502762553420641689609105930970475296818646832901275560347123962439165747653134366047003) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_21a7f35dc9aaa013
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-131253049987871377801 : Int) * (146438502762553420641689609105930970475296818646832901275560347123962439165747653134366047003 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-19220500123242464971760490104943031546472830191625392557012131351624461583651998359719729459349485182527536780403 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH1) = N3.frac (-19220500123242464971760490104943031546472830191625392557012131351624461583651998359719729459349485182527536780403) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-19220500123242464971760490104943031546472830191625392557012131351624461583651998359719729459349485182527536780403 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8313784350371561640896578984199111035506828962542918839891769402200098312966997096400438508649551436167262867663757 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH1)) = N3.frac (8313784350371561640896578984199111035506828962542918839891769402200098312966997096400438508649551436167262867663757) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8313784350371561640896578984199111035506828962542918839891769402200098312966997096400438508649551436167262867663757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8313784350371561640896578984199111035506828962542918839891769402200098312966997096400438508649551436167262867663757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P06AtanDown ^ 2)) * q11EdgeS003G032082P06AtanH1)) = q11EdgeS003G032082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P06AtanDown ^ 2) 0 5 q11EdgeS003G032082P06AtanH1 q11EdgeS003G032082P06AtanH0 q11EdgeS003G032082P06AtanH1_exact hBridge33
theorem q11EdgeS003G032082P06AtanP0_exact : (q11EdgeS003G032082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G032082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d6927942d05039b : q11EdgeS003G032082P06AtanP1 = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanP1_exact : (q11EdgeS003G032082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G032082P06AtanP1 = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4d6927942d05039b
  have hBridge2 : q11EdgeS003G032082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11456572349 : Int) * (11456572349 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P06AtanDown ^ 2) = (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) := pow_two q11EdgeS003G032082P06AtanDown
  have hBridge10 : (q11EdgeS003G032082P06AtanDown ^ 2) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (131253049987871377801 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P06AtanP0 * (q11EdgeS003G032082P06AtanDown ^ 2)) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131253049987871377801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (131253049987871377801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P06AtanP0 * (q11EdgeS003G032082P06AtanDown ^ 2)) = q11EdgeS003G032082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P06AtanDown ^ 2) 0 q11EdgeS003G032082P06AtanP0 q11EdgeS003G032082P06AtanP1 q11EdgeS003G032082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_62c429fd0a606274 : q11EdgeS003G032082P06AtanP2 = N3.frac (17227363131118662688314189576446075595601) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanP2_exact : (q11EdgeS003G032082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G032082P06AtanP2 = N3.frac (17227363131118662688314189576446075595601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_62c429fd0a606274
  have hBridge2 : q11EdgeS003G032082P06AtanP1 = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4d6927942d05039b
  have hBridge3 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11456572349 : Int) * (11456572349 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P06AtanDown ^ 2) = (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) := pow_two q11EdgeS003G032082P06AtanDown
  have hBridge10 : (q11EdgeS003G032082P06AtanDown ^ 2) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131253049987871377801 : Int) * (131253049987871377801 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (17227363131118662688314189576446075595601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P06AtanP1 * (q11EdgeS003G032082P06AtanDown ^ 2)) = N3.frac (17227363131118662688314189576446075595601) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17227363131118662688314189576446075595601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (17227363131118662688314189576446075595601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P06AtanP1 * (q11EdgeS003G032082P06AtanDown ^ 2)) = q11EdgeS003G032082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P06AtanDown ^ 2) 1 q11EdgeS003G032082P06AtanP1 q11EdgeS003G032082P06AtanP2 q11EdgeS003G032082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_806caad80022b3ea : q11EdgeS003G032082P06AtanP3 = N3.frac (2261143954207930210860116780202075084869619553054761564653401) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanP3_exact : (q11EdgeS003G032082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G032082P06AtanP3 = N3.frac (2261143954207930210860116780202075084869619553054761564653401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_806caad80022b3ea
  have hBridge2 : q11EdgeS003G032082P06AtanP2 = N3.frac (17227363131118662688314189576446075595601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_62c429fd0a606274
  have hBridge3 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11456572349 : Int) * (11456572349 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P06AtanDown ^ 2) = (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) := pow_two q11EdgeS003G032082P06AtanDown
  have hBridge10 : (q11EdgeS003G032082P06AtanDown ^ 2) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17227363131118662688314189576446075595601 : Int) * (131253049987871377801 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2261143954207930210860116780202075084869619553054761564653401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P06AtanP2 * (q11EdgeS003G032082P06AtanDown ^ 2)) = N3.frac (2261143954207930210860116780202075084869619553054761564653401) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2261143954207930210860116780202075084869619553054761564653401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2261143954207930210860116780202075084869619553054761564653401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P06AtanP2 * (q11EdgeS003G032082P06AtanDown ^ 2)) = q11EdgeS003G032082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P06AtanDown ^ 2) 2 q11EdgeS003G032082P06AtanP2 q11EdgeS003G032082P06AtanP3 q11EdgeS003G032082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2e0a50a02d6356dc : q11EdgeS003G032082P06AtanP4 = N3.frac (296782040451426613604392508940421207954055127097859795651666634747342786890551201) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanP4_exact : (q11EdgeS003G032082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G032082P06AtanP4 = N3.frac (296782040451426613604392508940421207954055127097859795651666634747342786890551201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2e0a50a02d6356dc
  have hBridge2 : q11EdgeS003G032082P06AtanP3 = N3.frac (2261143954207930210860116780202075084869619553054761564653401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_806caad80022b3ea
  have hBridge3 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11456572349 : Int) * (11456572349 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P06AtanDown ^ 2) = (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) := pow_two q11EdgeS003G032082P06AtanDown
  have hBridge10 : (q11EdgeS003G032082P06AtanDown ^ 2) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2261143954207930210860116780202075084869619553054761564653401 : Int) * (131253049987871377801 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (296782040451426613604392508940421207954055127097859795651666634747342786890551201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P06AtanP3 * (q11EdgeS003G032082P06AtanDown ^ 2)) = N3.frac (296782040451426613604392508940421207954055127097859795651666634747342786890551201) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296782040451426613604392508940421207954055127097859795651666634747342786890551201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (296782040451426613604392508940421207954055127097859795651666634747342786890551201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P06AtanP3 * (q11EdgeS003G032082P06AtanDown ^ 2)) = q11EdgeS003G032082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P06AtanDown ^ 2) 3 q11EdgeS003G032082P06AtanP3 q11EdgeS003G032082P06AtanP4 q11EdgeS003G032082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9fab9e34e0e8b37b : q11EdgeS003G032082P06AtanP5 = N3.frac (38953547990873562642664321388600921440809896668529798265069114630894312557340614831069784520205289001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanP5_exact : (q11EdgeS003G032082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G032082P06AtanP5 = N3.frac (38953547990873562642664321388600921440809896668529798265069114630894312557340614831069784520205289001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9fab9e34e0e8b37b
  have hBridge2 : q11EdgeS003G032082P06AtanP4 = N3.frac (296782040451426613604392508940421207954055127097859795651666634747342786890551201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2e0a50a02d6356dc
  have hBridge3 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11456572349 : Int) * (11456572349 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P06AtanDown ^ 2) = (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) := pow_two q11EdgeS003G032082P06AtanDown
  have hBridge10 : (q11EdgeS003G032082P06AtanDown ^ 2) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (296782040451426613604392508940421207954055127097859795651666634747342786890551201 : Int) * (131253049987871377801 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (38953547990873562642664321388600921440809896668529798265069114630894312557340614831069784520205289001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P06AtanP4 * (q11EdgeS003G032082P06AtanDown ^ 2)) = N3.frac (38953547990873562642664321388600921440809896668529798265069114630894312557340614831069784520205289001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38953547990873562642664321388600921440809896668529798265069114630894312557340614831069784520205289001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (38953547990873562642664321388600921440809896668529798265069114630894312557340614831069784520205289001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P06AtanP4 * (q11EdgeS003G032082P06AtanDown ^ 2)) = q11EdgeS003G032082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P06AtanDown ^ 2) 4 q11EdgeS003G032082P06AtanP4 q11EdgeS003G032082P06AtanP5 q11EdgeS003G032082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ffadbee084db8c9e : q11EdgeS003G032082P06AtanP6 = N3.frac (5112771981651074394323831367164070579017637766590513060902203100173793800822715134947338139675309184062794617785260866801) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanP6_exact : (q11EdgeS003G032082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G032082P06AtanP6 = N3.frac (5112771981651074394323831367164070579017637766590513060902203100173793800822715134947338139675309184062794617785260866801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ffadbee084db8c9e
  have hBridge2 : q11EdgeS003G032082P06AtanP5 = N3.frac (38953547990873562642664321388600921440809896668529798265069114630894312557340614831069784520205289001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9fab9e34e0e8b37b
  have hBridge3 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11456572349 : Int) * (11456572349 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (131253049987871377801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P06AtanDown ^ 2) = (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanDown) := pow_two q11EdgeS003G032082P06AtanDown
  have hBridge10 : (q11EdgeS003G032082P06AtanDown ^ 2) = N3.frac (131253049987871377801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38953547990873562642664321388600921440809896668529798265069114630894312557340614831069784520205289001 : Int) * (131253049987871377801 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (5112771981651074394323831367164070579017637766590513060902203100173793800822715134947338139675309184062794617785260866801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P06AtanP5 * (q11EdgeS003G032082P06AtanDown ^ 2)) = N3.frac (5112771981651074394323831367164070579017637766590513060902203100173793800822715134947338139675309184062794617785260866801) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5112771981651074394323831367164070579017637766590513060902203100173793800822715134947338139675309184062794617785260866801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (5112771981651074394323831367164070579017637766590513060902203100173793800822715134947338139675309184062794617785260866801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P06AtanP5 * (q11EdgeS003G032082P06AtanDown ^ 2)) = q11EdgeS003G032082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P06AtanDown ^ 2) 5 q11EdgeS003G032082P06AtanP5 q11EdgeS003G032082P06AtanP6 q11EdgeS003G032082P06AtanP5_exact hBridge19
def q11EdgeS003G032082P06AtanSeries : QI := ⟨((23389260382674594499274664878246099496217976190383070240660778899769075944560628991458305132409252101462411667407579455137413628718100922578854985771 : Rat) / (45045 * 2 ^ 481)), ((23389260382930785191179683608647810909719733451035646058735031522178774094952124222506048782888481867210711678150513070494202432428874703895490740181 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G032082P06AtanShifted : QI := ⟨((8801140759103272567265406722945519882650229666108284468372189076061157265445142721234131815797562067331840278791445200560754319847905388493300679549270890072881723 : Rat) / (4295825958251953125 * 2 ^ 481)), ((8801140759127704815616264971102796693654114310570556017887344394870196634299026286377053562087747531731328419316587259764890826897487757976288805414052666810713541 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G032082P06AtanPositive : QI := ⟨((33329151260265271783527044874765334788565487172244361377352886888867574000652970717374924242589201033673920874369356396854727760712627770914573840768697044893022779 : Rat) / (4295825958251953125 * 2 ^ 481)), ((33329151260289704032012008007498440027897489232340819839635877446454101720842809640304334397898033064806120032896526917363428175492659589296187773503437261278168517 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G032082P06AtanValue : QI := ⟨((683155380031 : Rat) / 549755813888), ((10674302813 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_c071fe6e58087352 : q11EdgeS003G032082P06AtanSeries.lo = N3.frac (23389260382674594499274664878246099496217976190383070240660778899769075944560628991458305132409252101462411667407579455137413628718100922578854985771) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42a85fb3478c6b72 : q11EdgeS003G032082P06AtanSeries.hi = N3.frac (23389260382930785191179683608647810909719733451035646058735031522178774094952124222506048782888481867210711678150513070494202432428874703895490740181) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanSeries_exact : atser q11EdgeS003G032082P06AtanRatio = q11EdgeS003G032082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082P06AtanRatio q11EdgeS003G032082P06AtanDown q11EdgeS003G032082P06AtanUp q11EdgeS003G032082P06AtanH0 q11EdgeS003G032082P06AtanP6 q11EdgeS003G032082P06AtanSeries
    q11EdgeS003G032082P06AtanDown_exact q11EdgeS003G032082P06AtanUp_exact q11EdgeS003G032082P06AtanH0_exact q11EdgeS003G032082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P06AtanDown = N3.frac (11456572349) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G032082P06AtanUp = N3.frac (91652578793) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082P06AtanH0 = N3.frac (8313784350371561640896578984199111035506828962542918839891769402200098312966997096400438508649551436167262867663757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1ae1f09d89341d8a
  have hBridge7 : q11EdgeS003G032082P06AtanP6 = N3.frac (5112771981651074394323831367164070579017637766590513060902203100173793800822715134947338139675309184062794617785260866801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ffadbee084db8c9e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (11456572349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456572349 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G032082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11456572349 : Int) * (8313784350371561640896578984199111035506828962542918839891769402200098312966997096400438508649551436167262867663757 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (95247471904015760971044814359070043399768293892941560706855203485929906097419247084184551249669248314847102308691044675655193 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanH0) = N3.frac (95247471904015760971044814359070043399768293892941560706855203485929906097419247084184551249669248314847102308691044675655193) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11456572349 : Int) * (5112771981651074394323831367164070579017637766590513060902203100173793800822715134947338139675309184062794617785260866801 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (58574842111725634272152328992790757541857888420018987939255533030633163152933131666141477702157247036159564297784643266344108685549 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanP6) = N3.frac (58574842111725634272152328992790757541857888420018987939255533030633163152933131666141477702157247036159564297784643266344108685549) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (58574842111725634272152328992790757541857888420018987939255533030633163152933131666141477702157247036159564297784643266344108685549 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (58574842111725634272152328992790757541857888420018987939255533030633163152933131666141477702157247036159564297784643266344108685549 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanP6) / (13 : Rat)) = N3.frac (58574842111725634272152328992790757541857888420018987939255533030633163152933131666141477702157247036159564297784643266344108685549) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((95247471904015760971044814359070043399768293892941560706855203485929906097419247084184551249669248314847102308691044675655193 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (58574842111725634272152328992790757541857888420018987939255533030633163152933131666141477702157247036159564297784643266344108685549 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (23389260382674594499274664878246099496217976190383070240660778899769075944560628991458305132409252101462411667407579455137413628718100922578854985771 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanH0) - ((q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanP6) / (13 : Rat))) = N3.frac (23389260382674594499274664878246099496217976190383070240660778899769075944560628991458305132409252101462411667407579455137413628718100922578854985771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((95247471904015760971044814359070043399768293892941560706855203485929906097419247084184551249669248314847102308691044675655193 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (58574842111725634272152328992790757541857888420018987939255533030633163152933131666141477702157247036159564297784643266344108685549 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (23389260382675000422930499136891605511857896230332835315827529631355494985404531279278954959011698461902887617129540040917997276295936687252045840341 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanH0) + ((q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanP6) / (13 : Rat))) = N3.frac (23389260382675000422930499136891605511857896230332835315827529631355494985404531279278954959011698461902887617129540040917997276295936687252045840341) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((91652578793 : Int) * 137438953472 - (11456572349 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G032082P06AtanUp - q11EdgeS003G032082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((23389260382675000422930499136891605511857896230332835315827529631355494985404531279278954959011698461902887617129540040917997276295936687252045840341 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (23389260382930785191179683608647810909719733451035646058735031522178774094952124222506048782888481867210711678150513070494202432428874703895490740181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanH0) + ((q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P06AtanUp - q11EdgeS003G032082P06AtanDown)) = N3.frac (23389260382930785191179683608647810909719733451035646058735031522178774094952124222506048782888481867210711678150513070494202432428874703895490740181) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G032082P06AtanSeries.lo = N3.frac (23389260382674594499274664878246099496217976190383070240660778899769075944560628991458305132409252101462411667407579455137413628718100922578854985771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c071fe6e58087352
  have hBridge52 : q11EdgeS003G032082P06AtanSeries.hi = N3.frac (23389260382930785191179683608647810909719733451035646058735031522178774094952124222506048782888481867210711678150513070494202432428874703895490740181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_42a85fb3478c6b72
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (23389260382674594499274664878246099496217976190383070240660778899769075944560628991458305132409252101462411667407579455137413628718100922578854985771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (23389260382674594499274664878246099496217976190383070240660778899769075944560628991458305132409252101462411667407579455137413628718100922578854985771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanH0) - ((q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanP6) / (13 : Rat))) = q11EdgeS003G032082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (23389260382930785191179683608647810909719733451035646058735031522178774094952124222506048782888481867210711678150513070494202432428874703895490740181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (23389260382930785191179683608647810909719733451035646058735031522178774094952124222506048782888481867210711678150513070494202432428874703895490740181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanH0) + ((q11EdgeS003G032082P06AtanDown * q11EdgeS003G032082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P06AtanUp - q11EdgeS003G032082P06AtanDown)) = q11EdgeS003G032082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_650f413bed15f52b : q11EdgeS003G032082P06AtanShifted.lo = N3.frac (8801140759103272567265406722945519882650229666108284468372189076061157265445142721234131815797562067331840278791445200560754319847905388493300679549270890072881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e072618b70938dfe : q11EdgeS003G032082P06AtanShifted.hi = N3.frac (8801140759127704815616264971102796693654114310570556017887344394870196634299026286377053562087747531731328419316587259764890826897487757976288805414052666810713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanShifted_exact : atanS q11EdgeS003G032082P06AtanReduced = q11EdgeS003G032082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082P06AtanReduced q11EdgeS003G032082P06AtanRatio q11EdgeS003G032082P06AtanIndex q11EdgeS003G032082P06AtanSeries q11EdgeS003G032082P06AtanShifted
    q11EdgeS003G032082P06AtanIndex_exact q11EdgeS003G032082P06AtanRatio_exact q11EdgeS003G032082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G032082P06AtanSeries.lo = N3.frac (23389260382674594499274664878246099496217976190383070240660778899769075944560628991458305132409252101462411667407579455137413628718100922578854985771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c071fe6e58087352
  have hBridge9 : q11EdgeS003G032082P06AtanSeries.hi = N3.frac (23389260382930785191179683608647810909719733451035646058735031522178774094952124222506048782888481867210711678150513070494202432428874703895490740181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_42a85fb3478c6b72
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (23389260382674594499274664878246099496217976190383070240660778899769075944560628991458305132409252101462411667407579455137413628718100922578854985771 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (8801140759103272567265406722945519882650229666108284468372189076061157265445142721234131815797562067331840278791445200560754319847905388493300679549270890072881723 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G032082P06AtanSeries.lo) = N3.frac (8801140759103272567265406722945519882650229666108284468372189076061157265445142721234131815797562067331840278791445200560754319847905388493300679549270890072881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (23389260382930785191179683608647810909719733451035646058735031522178774094952124222506048782888481867210711678150513070494202432428874703895490740181 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (8801140759127704815616264971102796693654114310570556017887344394870196634299026286377053562087747531731328419316587259764890826897487757976288805414052666810713541 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G032082P06AtanSeries.hi) = N3.frac (8801140759127704815616264971102796693654114310570556017887344394870196634299026286377053562087747531731328419316587259764890826897487757976288805414052666810713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G032082P06AtanShifted.lo = N3.frac (8801140759103272567265406722945519882650229666108284468372189076061157265445142721234131815797562067331840278791445200560754319847905388493300679549270890072881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_650f413bed15f52b
  have hBridge21 : q11EdgeS003G032082P06AtanShifted.hi = N3.frac (8801140759127704815616264971102796693654114310570556017887344394870196634299026286377053562087747531731328419316587259764890826897487757976288805414052666810713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e072618b70938dfe
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8801140759103272567265406722945519882650229666108284468372189076061157265445142721234131815797562067331840278791445200560754319847905388493300679549270890072881723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (8801140759103272567265406722945519882650229666108284468372189076061157265445142721234131815797562067331840278791445200560754319847905388493300679549270890072881723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G032082P06AtanSeries.lo) = q11EdgeS003G032082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8801140759127704815616264971102796693654114310570556017887344394870196634299026286377053562087747531731328419316587259764890826897487757976288805414052666810713541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (8801140759127704815616264971102796693654114310570556017887344394870196634299026286377053562087747531731328419316587259764890826897487757976288805414052666810713541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G032082P06AtanSeries.hi) = q11EdgeS003G032082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G032082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_efe416571812b58a : q11EdgeS003G032082P06AtanPositive.lo = N3.frac (33329151260265271783527044874765334788565487172244361377352886888867574000652970717374924242589201033673920874369356396854727760712627770914573840768697044893022779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7eb3420157610af : q11EdgeS003G032082P06AtanPositive.hi = N3.frac (33329151260289704032012008007498440027897489232340819839635877446454101720842809640304334397898033064806120032896526917363428175492659589296187773503437261278168517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G032082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P06AtanPositive_exact : atanP q11EdgeS003G032082P06AtanMagnitude = q11EdgeS003G032082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082P06AtanMagnitude q11EdgeS003G032082P06AtanReduced q11EdgeS003G032082P06AtanShifted q11EdgeS003G032082P06AtanPositive
    q11EdgeS003G032082P06AtanReduced_exact q11EdgeS003G032082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P06AtanMagnitude = N3.frac (1699273814400060153681) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (1 : Int) * 578521766825000000000 < (1699273814400060153681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120752047575060153680 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082P06AtanShifted.lo = N3.frac (8801140759103272567265406722945519882650229666108284468372189076061157265445142721234131815797562067331840278791445200560754319847905388493300679549270890072881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_650f413bed15f52b
  have hBridge24 : q11EdgeS003G032082P06AtanShifted.hi = N3.frac (8801140759127704815616264971102796693654114310570556017887344394870196634299026286377053562087747531731328419316587259764890826897487757976288805414052666810713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e072618b70938dfe
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (8801140759127704815616264971102796693654114310570556017887344394870196634299026286377053562087747531731328419316587259764890826897487757976288805414052666810713541 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (33329151260265271783527044874765334788565487172244361377352886888867574000652970717374924242589201033673920874369356396854727760712627770914573840768697044893022779 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P06AtanShifted.hi) = N3.frac (33329151260265271783527044874765334788565487172244361377352886888867574000652970717374924242589201033673920874369356396854727760712627770914573840768697044893022779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (8801140759103272567265406722945519882650229666108284468372189076061157265445142721234131815797562067331840278791445200560754319847905388493300679549270890072881723 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (33329151260289704032012008007498440027897489232340819839635877446454101720842809640304334397898033064806120032896526917363428175492659589296187773503437261278168517 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P06AtanShifted.lo) = N3.frac (33329151260289704032012008007498440027897489232340819839635877446454101720842809640304334397898033064806120032896526917363428175492659589296187773503437261278168517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082P06AtanPositive.lo = N3.frac (33329151260265271783527044874765334788565487172244361377352886888867574000652970717374924242589201033673920874369356396854727760712627770914573840768697044893022779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_efe416571812b58a
  have hBridge46 : q11EdgeS003G032082P06AtanPositive.hi = N3.frac (33329151260289704032012008007498440027897489232340819839635877446454101720842809640304334397898033064806120032896526917363428175492659589296187773503437261278168517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e7eb3420157610af
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (33329151260265271783527044874765334788565487172244361377352886888867574000652970717374924242589201033673920874369356396854727760712627770914573840768697044893022779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (33329151260265271783527044874765334788565487172244361377352886888867574000652970717374924242589201033673920874369356396854727760712627770914573840768697044893022779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P06AtanShifted.hi) = q11EdgeS003G032082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (33329151260289704032012008007498440027897489232340819839635877446454101720842809640304334397898033064806120032896526917363428175492659589296187773503437261278168517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (33329151260289704032012008007498440027897489232340819839635877446454101720842809640304334397898033064806120032896526917363428175492659589296187773503437261278168517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P06AtanShifted.lo) = q11EdgeS003G032082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082P06AtanValue_exact : atanI q11EdgeS003G032082P06AtanArgument = q11EdgeS003G032082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082P06AtanArgument q11EdgeS003G032082P06AtanMagnitude q11EdgeS003G032082P06AtanPositive q11EdgeS003G032082P06AtanValue
    q11EdgeS003G032082P06AtanMagnitude_exact q11EdgeS003G032082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P06AtanArgument = N3.frac (1699273814400060153681) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (0 : Int) * 578521766825000000000 ≤ (1699273814400060153681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1699273814400060153681 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P06AtanPositive.lo = N3.frac (33329151260265271783527044874765334788565487172244361377352886888867574000652970717374924242589201033673920874369356396854727760712627770914573840768697044893022779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_efe416571812b58a
  have hBridge10 : q11EdgeS003G032082P06AtanPositive.hi = N3.frac (33329151260289704032012008007498440027897489232340819839635877446454101720842809640304334397898033064806120032896526917363428175492659589296187773503437261278168517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e7eb3420157610af
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1366310760062 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (33329151260265271783527044874765334788565487172244361377352886888867574000652970717374924242589201033673920874369356396854727760712627770914573840768697044893022779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1406731809464196627214812354388144637372063414766443919969094718059095727526398823282008855100762049431460249128972418289408382058061522405710936928423523337109504 rfl
  have hInt13 : (33329151260265271783527044874765334788565487172244361377352886888867574000652970717374924242589201033673920874369356396854727760712627770914573840768697044893022779 : Int) * 1099511627776 < ((1366310760062 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25414245105701489038408670772449237916194984340731226347221976839238586076202914523260194745304930211481321296960917361435752991933626407057073063071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS003G032082P06AtanPositive.lo) = N3.frac (1366310760062) 1099511627776 := root129_rdn_cert (1366310760062 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1366310760064 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (33329151260289704032012008007498440027897489232340819839635877446454101720842809640304334397898033064806120032896526917363428175492659589296187773503437261278168517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1449296196228034892316218688594406069447435096809622781978982754437467809155455683898679794227674827345408431081467263683400617907906724118113479050480458705928191 rfl
  have hInt17 : (33329151260289704032012008007498440027897489232340819839635877446454101720842809640304334397898033064806120032896526917363428175492659589296187773503437261278168517 : Int) * 1099511627776 ≤ (1366310760064 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25371680718937650773307264438242976484119612658688047485212088802860213994573857662643523806178017433567373115008422516041760756083781205344670520949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS003G032082P06AtanPositive.hi) = N3.frac (1366310760064) 1099511627776 := root129_rup_cert (1366310760064 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082P06AtanValue.lo = N3.frac (683155380031) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G032082P06AtanValue.hi = N3.frac (10674302813) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1366310760062 : Int) * 549755813888 = (683155380031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082P06AtanPositive.lo) = q11EdgeS003G032082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1366310760064 : Int) * 8589934592 = (10674302813 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082P06AtanPositive.hi) = q11EdgeS003G032082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082P06 : EV := ⟨⟨((-366302741767 : Rat) / 1099511627776), ((-91575685441 : Rat) / 274877906944)⟩, ⟨((353886416821 : Rat) / 1099511627776), ((176943208411 : Rat) / 549755813888)⟩, ⟨((683155380031 : Rat) / 549755813888), ((10674302813 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS003G032082P06AtU_exact : edge q11EdgeS003G032082P06U q11EdgeS003G032082Y = q11EdgeS003G032082P06 := by
  refine q11Edge082_exact q11EdgeS003G032082P06U q11EdgeS003G032082Y q11EdgeS003G032082P06LogArgument q11EdgeS003G032082P06AtanArgument q11EdgeS003G032082P06LogValue q11EdgeS003G032082P06AtanValue q11EdgeS003G032082P06
    q11EdgeS003G032082P06LogArgument_exact q11EdgeS003G032082P06AtanArgument_exact q11EdgeS003G032082P06LogValue_exact q11EdgeS003G032082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P06U = N3.frac (1699273814400060153681) (1301057368805372845000) := rfl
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
  have hInt18 : (0 : Int) * 1301057368805372845000 ≤ (1699273814400060153681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1699273814400060153681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082P06LogValue.lo = N3.frac (353886416821) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G032082P06LogValue.hi = N3.frac (176943208411) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (353886416821 : Int) * (1099511627776 : Int) = (353886416821 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.lo) = N3.frac (353886416821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (176943208411 : Int) * (549755813888 : Int) = (176943208411 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.hi) = N3.frac (176943208411) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082P06AtanValue.lo = N3.frac (683155380031) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G032082P06AtanValue.hi = N3.frac (10674302813) (8589934592) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((353886416821 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-745625210955 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.lo) - (1 : Rat)) = N3.frac (-745625210955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (286105541081031012268107628544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1699273814400060153681 : Int) * (-745625210955 : Int) * (286105541081031012268107628544000 : Int) = (-253404279266470473770617068955071 : Int) * 1301057368805372845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.lo) - (1 : Rat))) = N3.frac (-253404279266470473770617068955071) (286105541081031012268107628544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (683155380031 : Int) * (2235199539695554783344590848 : Int) = (1235063304598557635223671875 : Int) * 260211473761074569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082P06AtanValue.lo) = N3.frac (1235063304598557635223671875) (2235199539695554783344590848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (286105541081031012268107628544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (286105541081031012268107628544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-253404279266470473770617068955071 : Int) * 2235199539695554783344590848 + (1235063304598557635223671875 : Int) * 286105541081031012268107628544000) * (286105541081031012268107628544000 : Int) = (-95316176277855096461987068955071 : Int) * 286105541081031012268107628544000 * 2235199539695554783344590848 := rfl
  have hBridge57 : ((q11EdgeS003G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P06AtanValue.lo)) = N3.frac (-95316176277855096461987068955071) (286105541081031012268107628544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((176943208411 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-372812605477 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.hi) - (1 : Rat)) = N3.frac (-372812605477) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1699273814400060153681 : Int) * (-372812605477 : Int) * (715263852702577530670269071360000 : Int) = (-633510698165326547519342642310837 : Int) * 1301057368805372845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.hi) - (1 : Rat))) = N3.frac (-633510698165326547519342642310837) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (34924992807743043489759232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (10674302813 : Int) * (34924992807743043489759232 : Int) = (19297864134380711183515625 : Int) * 260211473761074569 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082P06AtanValue.hi) = N3.frac (19297864134380711183515625) (34924992807743043489759232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (34924992807743043489759232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-633510698165326547519342642310837 : Int) * 34924992807743043489759232 + (19297864134380711183515625 : Int) * 715263852702577530670269071360000) * (715263852702577530670269071360000 : Int) = (-238290440693209582480942642310837 : Int) * 715263852702577530670269071360000 * 34924992807743043489759232 := rfl
  have hBridge77 : ((q11EdgeS003G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P06AtanValue.hi)) = N3.frac (-238290440693209582480942642310837) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (286105541081031012268107628544000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-366302741767 : Int) * 286105541081031012268107628544000 ≤ (-95316176277855096461987068955071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64098936186336934062319577595904 rfl
  have hInt80 : (-95316176277855096461987068955071 : Int) * 1099511627776 < ((-366302741767 : Int)+1) * 286105541081031012268107628544000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222006604894694078205788050948095 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P06AtanValue.lo))) = N3.frac (-366302741767) 1099511627776 := root129_rdn_cert (-366302741767 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (715263852702577530670269071360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-366302741764 : Int)-1) * 715263852702577530670269071360000 < (-238290440693209582480942642310837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299996703460361863369517315391487 rfl
  have hInt84 : (-238290440693209582480942642310837 : Int) * 1099511627776 ≤ (-366302741764 : Int) * 715263852702577530670269071360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 415267149242215667300751755968512 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P06AtanValue.hi))) = N3.frac (-366302741764) 1099511627776 := root129_rup_cert (-366302741764 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082P06.g.lo = N3.frac (-366302741767) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-366302741767 : Int) * 1099511627776 = (-366302741767 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P06AtanValue.lo))) = q11EdgeS003G032082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082P06.g.hi = N3.frac (-91575685441) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-366302741764 : Int) * 274877906944 = (-91575685441 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P06AtanValue.hi))) = q11EdgeS003G032082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082P06.l.lo = N3.frac (353886416821) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (353886416821 : Int) * 1099511627776 = (353886416821 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.lo) = q11EdgeS003G032082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082P06.l.hi = N3.frac (176943208411) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (176943208411 : Int) * 549755813888 = (176943208411 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P06LogValue.hi) = q11EdgeS003G032082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082P06.a.lo = N3.frac (683155380031) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (683155380031 : Int) * 549755813888 = (683155380031 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G032082P06AtanValue.lo = q11EdgeS003G032082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082P06.a.hi = N3.frac (10674302813) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (10674302813 : Int) * 8589934592 = (10674302813 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS003G032082P06AtanValue.hi = q11EdgeS003G032082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082P06_exact : edge (q11EdgeS003G032082X - pinnedEdge 6) q11EdgeS003G032082Y = q11EdgeS003G032082P06 := by
  rw [q11EdgeS003G032082P06U_exact]
  exact q11EdgeS003G032082P06AtU_exact

end Li2Lean.P0.Q11Data
end
