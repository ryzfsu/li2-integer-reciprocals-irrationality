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
def q11EdgeS003G032082F00U : Rat := ((3650859867608119421181 : Rat) / 1301057368805372845000)
def q11EdgeS003G032082F00LogArgument : Rat := ((13663465207601894938216399516271514471434761 : Rat) / 1692750276922759972597369339463394025000000)
def q11EdgeS003G032082F00AtanArgument : Rat := ((3650859867608119421181 : Rat) / 578521766825000000000)
theorem q11EdgeS003G032082F00U_exact : q11EdgeS003G032082X + frequencyEdge 0 = q11EdgeS003G032082F00U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 2 + (1 : Int) * 1301057368805372845000) * (1301057368805372845000 : Int) = (3650859867608119421181 : Int) * 1301057368805372845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G032082X + frequencyEdge 0) = N3.frac (3650859867608119421181) (1301057368805372845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082F00U = N3.frac (3650859867608119421181) (1301057368805372845000) := rfl
  have hInt9 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3650859867608119421181 : Int) * 1301057368805372845000 = (3650859867608119421181 : Int) * 1301057368805372845000 := rfl
  have hBridge12 : (q11EdgeS003G032082X + frequencyEdge 0) = q11EdgeS003G032082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082F00LogArgument_exact : q11EdgeS003G032082F00U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082F00LogArgument := by
  have hBridge1 : q11EdgeS003G032082F00U = N3.frac (3650859867608119421181) (1301057368805372845000) := rfl
  have hInt2 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3650859867608119421181 : Int) * (3650859867608119421181 : Int) * (1692750276922759972597369339463394025000000 : Int) = (13328777772911575267635774516271514471434761 : Int) * 1301057368805372845000 * 1301057368805372845000 := rfl
  have hBridge6 : (q11EdgeS003G032082F00U * q11EdgeS003G032082F00U) = N3.frac (13328777772911575267635774516271514471434761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00U ^ 2) = (q11EdgeS003G032082F00U * q11EdgeS003G032082F00U) := pow_two q11EdgeS003G032082F00U
  have hBridge8 : (q11EdgeS003G032082F00U ^ 2) = N3.frac (13328777772911575267635774516271514471434761) (1692750276922759972597369339463394025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13328777772911575267635774516271514471434761 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 1692750276922759972597369339463394025000000) * (1692750276922759972597369339463394025000000 : Int) = (13663465207601894938216399516271514471434761 : Int) * 1692750276922759972597369339463394025000000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082F00U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (13663465207601894938216399516271514471434761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082F00LogArgument = N3.frac (13663465207601894938216399516271514471434761) (1692750276922759972597369339463394025000000) := rfl
  have hInt23 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13663465207601894938216399516271514471434761 : Int) * 1692750276922759972597369339463394025000000 = (13663465207601894938216399516271514471434761 : Int) * 1692750276922759972597369339463394025000000 := rfl
  have hBridge26 : ((q11EdgeS003G032082F00U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082F00AtanArgument_exact : q11EdgeS003G032082F00U / q11EdgeS003G032082Y = q11EdgeS003G032082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G032082F00U = N3.frac (3650859867608119421181) (1301057368805372845000) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3650859867608119421181 : Int) * 260211473761074569 * (578521766825000000000 : Int) = (3650859867608119421181 : Int) * 1301057368805372845000 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082F00U / q11EdgeS003G032082Y) = N3.frac (3650859867608119421181) (578521766825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082F00AtanArgument = N3.frac (3650859867608119421181) (578521766825000000000) := rfl
  have hInt10 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3650859867608119421181 : Int) * 578521766825000000000 = (3650859867608119421181 : Int) * 578521766825000000000 := rfl
  have hBridge13 : (q11EdgeS003G032082F00U / q11EdgeS003G032082Y) = q11EdgeS003G032082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082F00LogK : Int := 3
def q11EdgeS003G032082F00LogDown : Rat := ((1109373535207 : Rat) / 1099511627776)
def q11EdgeS003G032082F00LogUp : Rat := ((138671691901 : Rat) / 137438953472)
def q11EdgeS003G032082F00LogY : Rat := ((9861907431 : Rat) / 2208885162983)
theorem q11EdgeS003G032082F00LogK_exact : logRed q11EdgeS003G032082F00LogArgument = q11EdgeS003G032082F00LogK := by
  have hBridge1 : q11EdgeS003G032082F00LogArgument = N3.frac (13663465207601894938216399516271514471434761) (1692750276922759972597369339463394025000000) := rfl
  have hInt2 : (1692750276922759972597369339463394025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (330391932279052490712646959628816746806841 : Int) * 13663465207601894938216399516271514471434761 + (-2666842672017582044389399516754060539112744 : Int) * 1692750276922759972597369339463394025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082F00LogArgument.num = (13663465207601894938216399516271514471434761 : Int) ∧ q11EdgeS003G032082F00LogArgument.den = (1692750276922759972597369339463394025000000 : Nat) := N3.canonical hInt2 (330391932279052490712646959628816746806841) (-2666842672017582044389399516754060539112744) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13663465207601894938216399516271514471434761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13663465207601894938216399516271514471434761 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13663465207601894938216399516271514471434761 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1692750276922759972597369339463394025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1692750276922759972597369339463394025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1692750276922759972597369339463394025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13542002215382079780778954715707152200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13663465207601894938216399516271514471434761 : Int) * 1 * (13542002215382079780778954715707152200000000 : Int) = (13663465207601894938216399516271514471434761 : Int) * 1692750276922759972597369339463394025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082F00LogArgument / pow2z (3 : Int)) = N3.frac (13663465207601894938216399516271514471434761) (13542002215382079780778954715707152200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13542002215382079780778954715707152200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13542002215382079780778954715707152199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13663465207601894938216399516271514471434761 : Int) * 3 ≤ (4 : Int) * 13542002215382079780778954715707152200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13177613238722634308466620314014065385695717 rfl
  have hBridge42 : (q11EdgeS003G032082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13542002215382079780778954715707152200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13542002215382079780778954715707152199999999 rfl
  have hInt45 : (2 : Int) * 13542002215382079780778954715707152200000000 ≤ (13663465207601894938216399516271514471434761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13906391192041525253091289117400239014304283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G032082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G032082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13663465207601894938216399516271514471434761 : Int) - (Nat.log2 1692750276922759972597369339463394025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G032082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G032082F00LogDown_exact : rdn (q11EdgeS003G032082F00LogArgument / pow2z q11EdgeS003G032082F00LogK) = q11EdgeS003G032082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G032082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G032082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F00LogArgument = N3.frac (13663465207601894938216399516271514471434761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13542002215382079780778954715707152200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13663465207601894938216399516271514471434761 : Int) * 1 * (13542002215382079780778954715707152200000000 : Int) = (13663465207601894938216399516271514471434761 : Int) * 1692750276922759972597369339463394025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F00LogArgument / pow2z q11EdgeS003G032082F00LogK) = N3.frac (13663465207601894938216399516271514471434761) (13542002215382079780778954715707152200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13542002215382079780778954715707152200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1109373535207 : Int) * 13542002215382079780778954715707152200000000 ≤ (13663465207601894938216399516271514471434761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11657592261583821083424787819566815899521536 rfl
  have hInt18 : (13663465207601894938216399516271514471434761 : Int) * 1099511627776 < ((1109373535207 : Int)+1) * 13542002215382079780778954715707152200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1884409953798258697354166896140336300478463 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082F00LogArgument / pow2z q11EdgeS003G032082F00LogK)) = N3.frac (1109373535207) 1099511627776 := root129_rdn_cert (1109373535207 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082F00LogDown = N3.frac (1109373535207) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1109373535207 : Int) * 1099511627776 = (1109373535207 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082F00LogArgument / pow2z q11EdgeS003G032082F00LogK)) = q11EdgeS003G032082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082F00LogUp_exact : rup (q11EdgeS003G032082F00LogArgument / pow2z q11EdgeS003G032082F00LogK) = q11EdgeS003G032082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G032082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G032082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F00LogArgument = N3.frac (13663465207601894938216399516271514471434761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13542002215382079780778954715707152200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13663465207601894938216399516271514471434761 : Int) * 1 * (13542002215382079780778954715707152200000000 : Int) = (13663465207601894938216399516271514471434761 : Int) * 1692750276922759972597369339463394025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F00LogArgument / pow2z q11EdgeS003G032082F00LogK) = N3.frac (13663465207601894938216399516271514471434761) (13542002215382079780778954715707152200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13542002215382079780778954715707152200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1109373535208 : Int)-1) * 13542002215382079780778954715707152200000000 < (13663465207601894938216399516271514471434761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11657592261583821083424787819566815899521535 rfl
  have hInt18 : (13663465207601894938216399516271514471434761 : Int) * 1099511627776 ≤ (1109373535208 : Int) * 13542002215382079780778954715707152200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1884409953798258697354166896140336300478464 rfl
  have hBridge19 : (rup (q11EdgeS003G032082F00LogArgument / pow2z q11EdgeS003G032082F00LogK)) = N3.frac (1109373535208) 1099511627776 := root129_rup_cert (1109373535208 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082F00LogUp = N3.frac (138671691901) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1109373535208 : Int) * 137438953472 = (138671691901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082F00LogArgument / pow2z q11EdgeS003G032082F00LogK)) = q11EdgeS003G032082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082F00LogY_exact : logCoordinate q11EdgeS003G032082F00LogDown = q11EdgeS003G032082F00LogY := by
  have hBridge1 : q11EdgeS003G032082F00LogDown = N3.frac (1109373535207) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1109373535207 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (9861907431 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082F00LogDown - (1 : Rat)) = N3.frac (9861907431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1109373535207 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2208885162983 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082F00LogDown + (1 : Rat)) = N3.frac (2208885162983) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9861907431 : Int) * 1099511627776 * (2208885162983 : Int) = (9861907431 : Int) * 1099511627776 * (2208885162983 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082F00LogDown - (1 : Rat)) / (q11EdgeS003G032082F00LogDown + (1 : Rat))) = N3.frac (9861907431) (2208885162983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082F00LogDown = ((q11EdgeS003G032082F00LogDown - (1 : Rat)) / (q11EdgeS003G032082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082F00LogDown = N3.frac (9861907431) (2208885162983) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt23 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9861907431 : Int) * 2208885162983 = (9861907431 : Int) * 2208885162983 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082F00LogDown = q11EdgeS003G032082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082F00LogH0 : Rat := ((1064620919730477669440042893814752076446585024062630194397339742639737003268634268593464672119314662374304008444528174804364108 : Rat) / 1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865)
def q11EdgeS003G032082F00LogH1 : Rat := ((218198131950893703770480874837240508580903512315832370884018477298531531875365778170210337169762965089 : Rat) / 654586566964504295959099907103766769896379683634401161043338783535784136086054924293694137315361084355)
def q11EdgeS003G032082F00LogH2 : Rat := ((8944081276332718259215531662181050004256133118698530101438757927781292769888 : Rat) / 44719769653847825973261463673884182211023215082670485023372510065990561754065)
def q11EdgeS003G032082F00LogH3 : Rat := ((261873751972843031185055065110849518342319597603415 : Rat) / 1833087843981057568070831463675328617211463556179117)
def q11EdgeS003G032082F00LogH4 : Rat := ((53671785610674377725219028 : Rat) / 483038192661397012872370611)
def q11EdgeS003G032082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082F00LogP1 : Rat := ((97257218177613019761 : Rat) / 4879173663246434473458289)
def q11EdgeS003G032082F00LogP2 : Rat := ((9458966487647820396614154584621376497121 : Rat) / 23806335636117630754166642385393878145603422807521)
def q11EdgeS003G032082F00LogP3 : Rat := ((919952767423893977227578380834629357171238759864173132608081 : Rat) / 116155245854150197333146658893205668080579779435507753307461065106468991569)
def q11EdgeS003G032082F00LogP4 : Rat := ((89472047014444544011756344237811332288960439086525493664411558656502364121288641 : Rat) / 566741616419484238925627625198066467442752972843637368868691587476869381892688246141726525814165441)
def q11EdgeS003G032082F00LogP5 : Rat := ((8701802397281482620295641182418574372725367062842798629499583097022648014953712808478394794717834801 : Rat) / 2765230768699660530438756918610353208853041254561252837136513002458602053522753087594120792750414515387160847176495658790449)
def q11EdgeS003G032082F00LogP6 : Rat := ((846313094290881163709977544246208832012439934397240565598018705994099999080365668668096707392529650744621948929146502561 : Rat) / 13492041139438076605632553173596844180610391081548321780987615189904178799642921945001513932785772821030156099508105623186632999897168135719793081761)
theorem q11EdgeS003G032082F00LogH6_exact : hsum (q11EdgeS003G032082F00LogY ^ 2) 6 0 = q11EdgeS003G032082F00LogH6 := by
  have hBridge1 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt2 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge6 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge8 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082F00LogH5_exact : hsum (q11EdgeS003G032082F00LogY ^ 2) 5 1 = q11EdgeS003G032082F00LogH5 := by
  have hBridge1 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt2 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge6 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge8 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97257218177613019761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4879173663246434473458289 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH6)) = q11EdgeS003G032082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F00LogY ^ 2) 5 0 q11EdgeS003G032082F00LogH6 q11EdgeS003G032082F00LogH5 q11EdgeS003G032082F00LogH6_exact hBridge32
theorem q11EdgeS003G032082F00LogH4_exact : hsum (q11EdgeS003G032082F00LogY ^ 2) 4 2 = q11EdgeS003G032082F00LogH4 := by
  have hBridge1 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt2 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge6 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge8 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F00LogH4 = N3.frac (53671785610674377725219028) (483038192661397012872370611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53670910295710779208041179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97257218177613019761 : Int) * (1 : Int) * (53670910295710779208041179 : Int) = (97257218177613019761 : Int) * 4879173663246434473458289 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH5) = N3.frac (97257218177613019761) (53670910295710779208041179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53670910295710779208041179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (483038192661397012872370611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53670910295710779208041179 + (97257218177613019761 : Int) * 9) * (483038192661397012872370611 : Int) = (53671785610674377725219028 : Int) * 9 * 53670910295710779208041179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH5)) = N3.frac (53671785610674377725219028) (483038192661397012872370611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (483038192661397012872370611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (483038192661397012872370611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53671785610674377725219028 : Int) * 483038192661397012872370611 = (53671785610674377725219028 : Int) * 483038192661397012872370611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH5)) = q11EdgeS003G032082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F00LogY ^ 2) 4 1 q11EdgeS003G032082F00LogH5 q11EdgeS003G032082F00LogH4 q11EdgeS003G032082F00LogH5_exact hBridge32
theorem q11EdgeS003G032082F00LogH3_exact : hsum (q11EdgeS003G032082F00LogY ^ 2) 3 3 = q11EdgeS003G032082F00LogH3 := by
  have hBridge1 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt2 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge6 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge8 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F00LogH3 = N3.frac (261873751972843031185055065110849518342319597603415) (1833087843981057568070831463675328617211463556179117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F00LogH4 = N3.frac (53671785610674377725219028) (483038192661397012872370611) := rfl
  have hInt19 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (483038192661397012872370611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261869691997293938295833066239332659601637650882731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97257218177613019761 : Int) * (53671785610674377725219028 : Int) * (261869691997293938295833066239332659601637650882731 : Int) = (579996507013269888856981645265534383135245812 : Int) * 4879173663246434473458289 * 483038192661397012872370611 := rfl
  have hBridge23 : ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH4) = N3.frac (579996507013269888856981645265534383135245812) (261869691997293938295833066239332659601637650882731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261869691997293938295833066239332659601637650882731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1833087843981057568070831463675328617211463556179117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261869691997293938295833066239332659601637650882731 + (579996507013269888856981645265534383135245812 : Int) * 7) * (1833087843981057568070831463675328617211463556179117 : Int) = (261873751972843031185055065110849518342319597603415 : Int) * 7 * 261869691997293938295833066239332659601637650882731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH4)) = N3.frac (261873751972843031185055065110849518342319597603415) (1833087843981057568070831463675328617211463556179117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1833087843981057568070831463675328617211463556179117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1833087843981057568070831463675328617211463556179117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (261873751972843031185055065110849518342319597603415 : Int) * 1833087843981057568070831463675328617211463556179117 = (261873751972843031185055065110849518342319597603415 : Int) * 1833087843981057568070831463675328617211463556179117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH4)) = q11EdgeS003G032082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F00LogY ^ 2) 3 2 q11EdgeS003G032082F00LogH4 q11EdgeS003G032082F00LogH3 q11EdgeS003G032082F00LogH4_exact hBridge32
theorem q11EdgeS003G032082F00LogH2_exact : hsum (q11EdgeS003G032082F00LogY ^ 2) 2 4 = q11EdgeS003G032082F00LogH2 := by
  have hBridge1 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt2 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge6 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge8 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F00LogH2 = N3.frac (8944081276332718259215531662181050004256133118698530101438757927781292769888) (44719769653847825973261463673884182211023215082670485023372510065990561754065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F00LogH3 = N3.frac (261873751972843031185055065110849518342319597603415) (1833087843981057568070831463675328617211463556179117) := rfl
  have hInt19 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1833087843981057568070831463675328617211463556179117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8943953930769565194652292734776836442204643016534097004674502013198112350813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97257218177613019761 : Int) * (261873751972843031185055065110849518342319597603415 : Int) * (8943953930769565194652292734776836442204643016534097004674502013198112350813 : Int) = (25469112630612912647785480842712410298020432886619352851182916636083815 : Int) * 4879173663246434473458289 * 1833087843981057568070831463675328617211463556179117 := rfl
  have hBridge23 : ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH3) = N3.frac (25469112630612912647785480842712410298020432886619352851182916636083815) (8943953930769565194652292734776836442204643016534097004674502013198112350813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8943953930769565194652292734776836442204643016534097004674502013198112350813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44719769653847825973261463673884182211023215082670485023372510065990561754065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8943953930769565194652292734776836442204643016534097004674502013198112350813 + (25469112630612912647785480842712410298020432886619352851182916636083815 : Int) * 5) * (44719769653847825973261463673884182211023215082670485023372510065990561754065 : Int) = (8944081276332718259215531662181050004256133118698530101438757927781292769888 : Int) * 5 * 8943953930769565194652292734776836442204643016534097004674502013198112350813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH3)) = N3.frac (8944081276332718259215531662181050004256133118698530101438757927781292769888) (44719769653847825973261463673884182211023215082670485023372510065990561754065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44719769653847825973261463673884182211023215082670485023372510065990561754065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44719769653847825973261463673884182211023215082670485023372510065990561754065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8944081276332718259215531662181050004256133118698530101438757927781292769888 : Int) * 44719769653847825973261463673884182211023215082670485023372510065990561754065 = (8944081276332718259215531662181050004256133118698530101438757927781292769888 : Int) * 44719769653847825973261463673884182211023215082670485023372510065990561754065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH3)) = q11EdgeS003G032082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F00LogY ^ 2) 2 3 q11EdgeS003G032082F00LogH3 q11EdgeS003G032082F00LogH2 q11EdgeS003G032082F00LogH3_exact hBridge32
theorem q11EdgeS003G032082F00LogH1_exact : hsum (q11EdgeS003G032082F00LogY ^ 2) 1 5 = q11EdgeS003G032082F00LogH1 := by
  have hBridge1 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt2 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge6 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge8 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F00LogH1 = N3.frac (218198131950893703770480874837240508580903512315832370884018477298531531875365778170210337169762965089) (654586566964504295959099907103766769896379683634401161043338783535784136086054924293694137315361084355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F00LogH2 = N3.frac (8944081276332718259215531662181050004256133118698530101438757927781292769888) (44719769653847825973261463673884182211023215082670485023372510065990561754065) := rfl
  have hInt19 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44719769653847825973261463673884182211023215082670485023372510065990561754065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218195522321501431986366635701255589965459894544800387014446261178594712028684974764564712438453694785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97257218177613019761 : Int) * (8944081276332718259215531662181050004256133118698530101438757927781292769888 : Int) * (218195522321501431986366635701255589965459894544800387014446261178594712028684974764564712438453694785 : Int) = (869876464090594704746378661639538481205923677327956524072039978939948893601135215208243769756768 : Int) * 4879173663246434473458289 * 44719769653847825973261463673884182211023215082670485023372510065990561754065 := rfl
  have hBridge23 : ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH2) = N3.frac (869876464090594704746378661639538481205923677327956524072039978939948893601135215208243769756768) (218195522321501431986366635701255589965459894544800387014446261178594712028684974764564712438453694785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (218195522321501431986366635701255589965459894544800387014446261178594712028684974764564712438453694785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (654586566964504295959099907103766769896379683634401161043338783535784136086054924293694137315361084355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 218195522321501431986366635701255589965459894544800387014446261178594712028684974764564712438453694785 + (869876464090594704746378661639538481205923677327956524072039978939948893601135215208243769756768 : Int) * 3) * (654586566964504295959099907103766769896379683634401161043338783535784136086054924293694137315361084355 : Int) = (218198131950893703770480874837240508580903512315832370884018477298531531875365778170210337169762965089 : Int) * 3 * 218195522321501431986366635701255589965459894544800387014446261178594712028684974764564712438453694785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH2)) = N3.frac (218198131950893703770480874837240508580903512315832370884018477298531531875365778170210337169762965089) (654586566964504295959099907103766769896379683634401161043338783535784136086054924293694137315361084355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (654586566964504295959099907103766769896379683634401161043338783535784136086054924293694137315361084355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (654586566964504295959099907103766769896379683634401161043338783535784136086054924293694137315361084355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (218198131950893703770480874837240508580903512315832370884018477298531531875365778170210337169762965089 : Int) * 654586566964504295959099907103766769896379683634401161043338783535784136086054924293694137315361084355 = (218198131950893703770480874837240508580903512315832370884018477298531531875365778170210337169762965089 : Int) * 654586566964504295959099907103766769896379683634401161043338783535784136086054924293694137315361084355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH2)) = q11EdgeS003G032082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F00LogY ^ 2) 1 4 q11EdgeS003G032082F00LogH2 q11EdgeS003G032082F00LogH1 q11EdgeS003G032082F00LogH2_exact hBridge32
theorem q11EdgeS003G032082F00LogH0_exact : hsum (q11EdgeS003G032082F00LogY ^ 2) 0 6 = q11EdgeS003G032082F00LogH0 := by
  have hBridge1 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt2 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge6 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge8 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F00LogH0 = N3.frac (1064620919730477669440042893814752076446585024062630194397339742639737003268634268593464672119314662374304008444528174804364108) (1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F00LogH1 = N3.frac (218198131950893703770480874837240508580903512315832370884018477298531531875365778170210337169762965089) (654586566964504295959099907103766769896379683634401161043338783535784136086054924293694137315361084355) := rfl
  have hInt19 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (654586566964504295959099907103766769896379683634401161043338783535784136086054924293694137315361084355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97257218177613019761 : Int) * (218198131950893703770480874837240508580903512315832370884018477298531531875365778170210337169762965089 : Int) * (1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865 : Int) = (7073781108365221121480149766091038164141056547852099782236693175212662374329869728166910405073950247082281577346170041243 : Int) * 4879173663246434473458289 * 654586566964504295959099907103766769896379683634401161043338783535784136086054924293694137315361084355 := rfl
  have hBridge23 : ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH1) = N3.frac (7073781108365221121480149766091038164141056547852099782236693175212662374329869728166910405073950247082281577346170041243) (1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865 + (7073781108365221121480149766091038164141056547852099782236693175212662374329869728166910405073950247082281577346170041243 : Int) * 1) * (1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865 : Int) = (1064620919730477669440042893814752076446585024062630194397339742639737003268634268593464672119314662374304008444528174804364108 : Int) * 1 * 1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH1)) = N3.frac (1064620919730477669440042893814752076446585024062630194397339742639737003268634268593464672119314662374304008444528174804364108) (1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1064620919730477669440042893814752076446585024062630194397339742639737003268634268593464672119314662374304008444528174804364108 : Int) * 1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865 = (1064620919730477669440042893814752076446585024062630194397339742639737003268634268593464672119314662374304008444528174804364108 : Int) * 1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082F00LogY ^ 2) * q11EdgeS003G032082F00LogH1)) = q11EdgeS003G032082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F00LogY ^ 2) 0 5 q11EdgeS003G032082F00LogH1 q11EdgeS003G032082F00LogH0 q11EdgeS003G032082F00LogH1_exact hBridge32
theorem q11EdgeS003G032082F00LogP0_exact : (q11EdgeS003G032082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082F00LogP0 := by
  have hBridge1 : q11EdgeS003G032082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082F00LogP1_exact : (q11EdgeS003G032082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082F00LogP1 := by
  have hBridge1 : q11EdgeS003G032082F00LogP1 = N3.frac (97257218177613019761) (4879173663246434473458289) := rfl
  have hBridge2 : q11EdgeS003G032082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt4 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge8 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge10 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (97257218177613019761 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 1 * 4879173663246434473458289 := rfl
  have hBridge15 : (q11EdgeS003G032082F00LogP0 * (q11EdgeS003G032082F00LogY ^ 2)) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97257218177613019761 : Int) * 4879173663246434473458289 = (97257218177613019761 : Int) * 4879173663246434473458289 := rfl
  have hBridge19 : (q11EdgeS003G032082F00LogP0 * (q11EdgeS003G032082F00LogY ^ 2)) = q11EdgeS003G032082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F00LogY ^ 2) 0 q11EdgeS003G032082F00LogP0 q11EdgeS003G032082F00LogP1 q11EdgeS003G032082F00LogP0_exact hBridge19
theorem q11EdgeS003G032082F00LogP2_exact : (q11EdgeS003G032082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082F00LogP2 := by
  have hBridge1 : q11EdgeS003G032082F00LogP2 = N3.frac (9458966487647820396614154584621376497121) (23806335636117630754166642385393878145603422807521) := rfl
  have hBridge2 : q11EdgeS003G032082F00LogP1 = N3.frac (97257218177613019761) (4879173663246434473458289) := rfl
  have hBridge3 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt4 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge8 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge10 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge9.trans hBridge8
  have hInt11 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23806335636117630754166642385393878145603422807521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97257218177613019761 : Int) * (97257218177613019761 : Int) * (23806335636117630754166642385393878145603422807521 : Int) = (9458966487647820396614154584621376497121 : Int) * 4879173663246434473458289 * 4879173663246434473458289 := rfl
  have hBridge15 : (q11EdgeS003G032082F00LogP1 * (q11EdgeS003G032082F00LogY ^ 2)) = N3.frac (9458966487647820396614154584621376497121) (23806335636117630754166642385393878145603422807521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23806335636117630754166642385393878145603422807521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23806335636117630754166642385393878145603422807521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9458966487647820396614154584621376497121 : Int) * 23806335636117630754166642385393878145603422807521 = (9458966487647820396614154584621376497121 : Int) * 23806335636117630754166642385393878145603422807521 := rfl
  have hBridge19 : (q11EdgeS003G032082F00LogP1 * (q11EdgeS003G032082F00LogY ^ 2)) = q11EdgeS003G032082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F00LogY ^ 2) 1 q11EdgeS003G032082F00LogP1 q11EdgeS003G032082F00LogP2 q11EdgeS003G032082F00LogP1_exact hBridge19
theorem q11EdgeS003G032082F00LogP3_exact : (q11EdgeS003G032082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082F00LogP3 := by
  have hBridge1 : q11EdgeS003G032082F00LogP3 = N3.frac (919952767423893977227578380834629357171238759864173132608081) (116155245854150197333146658893205668080579779435507753307461065106468991569) := rfl
  have hBridge2 : q11EdgeS003G032082F00LogP2 = N3.frac (9458966487647820396614154584621376497121) (23806335636117630754166642385393878145603422807521) := rfl
  have hBridge3 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt4 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge8 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge10 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge9.trans hBridge8
  have hInt11 : (23806335636117630754166642385393878145603422807521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116155245854150197333146658893205668080579779435507753307461065106468991569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9458966487647820396614154584621376497121 : Int) * (97257218177613019761 : Int) * (116155245854150197333146658893205668080579779435507753307461065106468991569 : Int) = (919952767423893977227578380834629357171238759864173132608081 : Int) * 23806335636117630754166642385393878145603422807521 * 4879173663246434473458289 := rfl
  have hBridge15 : (q11EdgeS003G032082F00LogP2 * (q11EdgeS003G032082F00LogY ^ 2)) = N3.frac (919952767423893977227578380834629357171238759864173132608081) (116155245854150197333146658893205668080579779435507753307461065106468991569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (116155245854150197333146658893205668080579779435507753307461065106468991569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (116155245854150197333146658893205668080579779435507753307461065106468991569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (919952767423893977227578380834629357171238759864173132608081 : Int) * 116155245854150197333146658893205668080579779435507753307461065106468991569 = (919952767423893977227578380834629357171238759864173132608081 : Int) * 116155245854150197333146658893205668080579779435507753307461065106468991569 := rfl
  have hBridge19 : (q11EdgeS003G032082F00LogP2 * (q11EdgeS003G032082F00LogY ^ 2)) = q11EdgeS003G032082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F00LogY ^ 2) 2 q11EdgeS003G032082F00LogP2 q11EdgeS003G032082F00LogP3 q11EdgeS003G032082F00LogP2_exact hBridge19
theorem q11EdgeS003G032082F00LogP4_exact : (q11EdgeS003G032082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082F00LogP4 := by
  have hBridge1 : q11EdgeS003G032082F00LogP4 = N3.frac (89472047014444544011756344237811332288960439086525493664411558656502364121288641) (566741616419484238925627625198066467442752972843637368868691587476869381892688246141726525814165441) := rfl
  have hBridge2 : q11EdgeS003G032082F00LogP3 = N3.frac (919952767423893977227578380834629357171238759864173132608081) (116155245854150197333146658893205668080579779435507753307461065106468991569) := rfl
  have hBridge3 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt4 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge8 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge10 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge9.trans hBridge8
  have hInt11 : (116155245854150197333146658893205668080579779435507753307461065106468991569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (566741616419484238925627625198066467442752972843637368868691587476869381892688246141726525814165441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (919952767423893977227578380834629357171238759864173132608081 : Int) * (97257218177613019761 : Int) * (566741616419484238925627625198066467442752972843637368868691587476869381892688246141726525814165441 : Int) = (89472047014444544011756344237811332288960439086525493664411558656502364121288641 : Int) * 116155245854150197333146658893205668080579779435507753307461065106468991569 * 4879173663246434473458289 := rfl
  have hBridge15 : (q11EdgeS003G032082F00LogP3 * (q11EdgeS003G032082F00LogY ^ 2)) = N3.frac (89472047014444544011756344237811332288960439086525493664411558656502364121288641) (566741616419484238925627625198066467442752972843637368868691587476869381892688246141726525814165441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (566741616419484238925627625198066467442752972843637368868691587476869381892688246141726525814165441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (566741616419484238925627625198066467442752972843637368868691587476869381892688246141726525814165441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89472047014444544011756344237811332288960439086525493664411558656502364121288641 : Int) * 566741616419484238925627625198066467442752972843637368868691587476869381892688246141726525814165441 = (89472047014444544011756344237811332288960439086525493664411558656502364121288641 : Int) * 566741616419484238925627625198066467442752972843637368868691587476869381892688246141726525814165441 := rfl
  have hBridge19 : (q11EdgeS003G032082F00LogP3 * (q11EdgeS003G032082F00LogY ^ 2)) = q11EdgeS003G032082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F00LogY ^ 2) 3 q11EdgeS003G032082F00LogP3 q11EdgeS003G032082F00LogP4 q11EdgeS003G032082F00LogP3_exact hBridge19
theorem q11EdgeS003G032082F00LogP5_exact : (q11EdgeS003G032082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082F00LogP5 := by
  have hBridge1 : q11EdgeS003G032082F00LogP5 = N3.frac (8701802397281482620295641182418574372725367062842798629499583097022648014953712808478394794717834801) (2765230768699660530438756918610353208853041254561252837136513002458602053522753087594120792750414515387160847176495658790449) := rfl
  have hBridge2 : q11EdgeS003G032082F00LogP4 = N3.frac (89472047014444544011756344237811332288960439086525493664411558656502364121288641) (566741616419484238925627625198066467442752972843637368868691587476869381892688246141726525814165441) := rfl
  have hBridge3 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt4 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge8 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge10 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge9.trans hBridge8
  have hInt11 : (566741616419484238925627625198066467442752972843637368868691587476869381892688246141726525814165441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2765230768699660530438756918610353208853041254561252837136513002458602053522753087594120792750414515387160847176495658790449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89472047014444544011756344237811332288960439086525493664411558656502364121288641 : Int) * (97257218177613019761 : Int) * (2765230768699660530438756918610353208853041254561252837136513002458602053522753087594120792750414515387160847176495658790449 : Int) = (8701802397281482620295641182418574372725367062842798629499583097022648014953712808478394794717834801 : Int) * 566741616419484238925627625198066467442752972843637368868691587476869381892688246141726525814165441 * 4879173663246434473458289 := rfl
  have hBridge15 : (q11EdgeS003G032082F00LogP4 * (q11EdgeS003G032082F00LogY ^ 2)) = N3.frac (8701802397281482620295641182418574372725367062842798629499583097022648014953712808478394794717834801) (2765230768699660530438756918610353208853041254561252837136513002458602053522753087594120792750414515387160847176495658790449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2765230768699660530438756918610353208853041254561252837136513002458602053522753087594120792750414515387160847176495658790449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2765230768699660530438756918610353208853041254561252837136513002458602053522753087594120792750414515387160847176495658790449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8701802397281482620295641182418574372725367062842798629499583097022648014953712808478394794717834801 : Int) * 2765230768699660530438756918610353208853041254561252837136513002458602053522753087594120792750414515387160847176495658790449 = (8701802397281482620295641182418574372725367062842798629499583097022648014953712808478394794717834801 : Int) * 2765230768699660530438756918610353208853041254561252837136513002458602053522753087594120792750414515387160847176495658790449 := rfl
  have hBridge19 : (q11EdgeS003G032082F00LogP4 * (q11EdgeS003G032082F00LogY ^ 2)) = q11EdgeS003G032082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F00LogY ^ 2) 4 q11EdgeS003G032082F00LogP4 q11EdgeS003G032082F00LogP5 q11EdgeS003G032082F00LogP4_exact hBridge19
theorem q11EdgeS003G032082F00LogP6_exact : (q11EdgeS003G032082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082F00LogP6 := by
  have hBridge1 : q11EdgeS003G032082F00LogP6 = N3.frac (846313094290881163709977544246208832012439934397240565598018705994099999080365668668096707392529650744621948929146502561) (13492041139438076605632553173596844180610391081548321780987615189904178799642921945001513932785772821030156099508105623186632999897168135719793081761) := rfl
  have hBridge2 : q11EdgeS003G032082F00LogP5 = N3.frac (8701802397281482620295641182418574372725367062842798629499583097022648014953712808478394794717834801) (2765230768699660530438756918610353208853041254561252837136513002458602053522753087594120792750414515387160847176495658790449) := rfl
  have hBridge3 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hInt4 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge8 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge10 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge9.trans hBridge8
  have hInt11 : (2765230768699660530438756918610353208853041254561252837136513002458602053522753087594120792750414515387160847176495658790449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13492041139438076605632553173596844180610391081548321780987615189904178799642921945001513932785772821030156099508105623186632999897168135719793081761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8701802397281482620295641182418574372725367062842798629499583097022648014953712808478394794717834801 : Int) * (97257218177613019761 : Int) * (13492041139438076605632553173596844180610391081548321780987615189904178799642921945001513932785772821030156099508105623186632999897168135719793081761 : Int) = (846313094290881163709977544246208832012439934397240565598018705994099999080365668668096707392529650744621948929146502561 : Int) * 2765230768699660530438756918610353208853041254561252837136513002458602053522753087594120792750414515387160847176495658790449 * 4879173663246434473458289 := rfl
  have hBridge15 : (q11EdgeS003G032082F00LogP5 * (q11EdgeS003G032082F00LogY ^ 2)) = N3.frac (846313094290881163709977544246208832012439934397240565598018705994099999080365668668096707392529650744621948929146502561) (13492041139438076605632553173596844180610391081548321780987615189904178799642921945001513932785772821030156099508105623186632999897168135719793081761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13492041139438076605632553173596844180610391081548321780987615189904178799642921945001513932785772821030156099508105623186632999897168135719793081761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13492041139438076605632553173596844180610391081548321780987615189904178799642921945001513932785772821030156099508105623186632999897168135719793081761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (846313094290881163709977544246208832012439934397240565598018705994099999080365668668096707392529650744621948929146502561 : Int) * 13492041139438076605632553173596844180610391081548321780987615189904178799642921945001513932785772821030156099508105623186632999897168135719793081761 = (846313094290881163709977544246208832012439934397240565598018705994099999080365668668096707392529650744621948929146502561 : Int) * 13492041139438076605632553173596844180610391081548321780987615189904178799642921945001513932785772821030156099508105623186632999897168135719793081761 := rfl
  have hBridge19 : (q11EdgeS003G032082F00LogP5 * (q11EdgeS003G032082F00LogY ^ 2)) = q11EdgeS003G032082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F00LogY ^ 2) 5 q11EdgeS003G032082F00LogP5 q11EdgeS003G032082F00LogP6 q11EdgeS003G032082F00LogP5_exact hBridge19
def q11EdgeS003G032082F00LogPositive : QI := ⟨((574047024255 : Rat) / 274877906944), ((1148094048511 : Rat) / 549755813888)⟩
theorem q11EdgeS003G032082F00LogPositive_exact : logPos q11EdgeS003G032082F00LogArgument q11EdgeS003G032082F00LogK = q11EdgeS003G032082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082F00LogArgument q11EdgeS003G032082F00LogK q11EdgeS003G032082F00LogDown q11EdgeS003G032082F00LogUp q11EdgeS003G032082F00LogY q11EdgeS003G032082F00LogH0 q11EdgeS003G032082F00LogP6 q11EdgeS003G032082F00LogPositive
    q11EdgeS003G032082F00LogDown_exact q11EdgeS003G032082F00LogUp_exact q11EdgeS003G032082F00LogY_exact q11EdgeS003G032082F00LogH0_exact q11EdgeS003G032082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F00LogDown = N3.frac (1109373535207) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082F00LogUp = N3.frac (138671691901) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G032082F00LogY = N3.frac (9861907431) (2208885162983) := rfl
  have hBridge7 : q11EdgeS003G032082F00LogH0 = N3.frac (1064620919730477669440042893814752076446585024062630194397339742639737003268634268593464672119314662374304008444528174804364108) (1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865) := rfl
  have hBridge8 : q11EdgeS003G032082F00LogP6 = N3.frac (846313094290881163709977544246208832012439934397240565598018705994099999080365668668096707392529650744621948929146502561) (13492041139438076605632553173596844180610391081548321780987615189904178799642921945001513932785772821030156099508105623186632999897168135719793081761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1109373535207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1109373535206 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2208885162983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2208885162982 rfl
  have hInt15 : (0 : Int) * 2208885162983 ≤ (9861907431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9861907431 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G032082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9861907431 : Int) * (1064620919730477669440042893814752076446585024062630194397339742639737003268634268593464672119314662374304008444528174804364108 : Int) * (2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295 : Int) = (10499192959488052245430320623470447440131256923376566523532099374570449908420615582663139168009447787496404804332179158392025367914886548 : Int) * 2208885162983 * 1064613845949369304218921413664985985408420883006082342297557505946561790606259938723736505208909588424056926162950828634322865 := rfl
  have hBridge21 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogH0) = N3.frac (10499192959488052245430320623470447440131256923376566523532099374570449908420615582663139168009447787496404804332179158392025367914886548) (2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10499192959488052245430320623470447440131256923376566523532099374570449908420615582663139168009447787496404804332179158392025367914886548 : Int) * (2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295 : Int) = (20998385918976104490860641246940894880262513846753133047064198749140899816841231165326278336018895574992809608664358316784050735829773096 : Int) * 1 * 2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogH0)) = N3.frac (20998385918976104490860641246940894880262513846753133047064198749140899816841231165326278336018895574992809608664358316784050735829773096) (2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13492041139438076605632553173596844180610391081548321780987615189904178799642921945001513932785772821030156099508105623186632999897168135719793081761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29802369491261016872068701632670879050222038792589234401186957209455978484002028942687016465603247105004808045819893455602184617804862459709569405424682329653063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9861907431 : Int) * (846313094290881163709977544246208832012439934397240565598018705994099999080365668668096707392529650744621948929146502561 : Int) * (29802369491261016872068701632670879050222038792589234401186957209455978484002028942687016465603247105004808045819893455602184617804862459709569405424682329653063 : Int) = (8346261393539844623929355072444818174001312073473299239765743635520219023087751354035186791261020796566221881430052386093986430791 : Int) * 2208885162983 * 13492041139438076605632553173596844180610391081548321780987615189904178799642921945001513932785772821030156099508105623186632999897168135719793081761 := rfl
  have hBridge31 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogP6) = N3.frac (8346261393539844623929355072444818174001312073473299239765743635520219023087751354035186791261020796566221881430052386093986430791) (29802369491261016872068701632670879050222038792589234401186957209455978484002028942687016465603247105004808045819893455602184617804862459709569405424682329653063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2208885162983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (9861907431 : Int) * (9861907431 : Int) * (4879173663246434473458289 : Int) = (97257218177613019761 : Int) * 2208885162983 * 2208885162983 := rfl
  have hBridge36 : (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) = N3.frac (97257218177613019761) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G032082F00LogY ^ 2) = (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogY) := pow_two q11EdgeS003G032082F00LogY
  have hBridge38 : (q11EdgeS003G032082F00LogY ^ 2) = N3.frac (97257218177613019761) (4879173663246434473458289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4879173663246434473458289 - (97257218177613019761 : Int) * 1) * (4879173663246434473458289 : Int) = (4879076406028256860438528 : Int) * 1 * 4879173663246434473458289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G032082F00LogY ^ 2)) = N3.frac (4879076406028256860438528) (4879173663246434473458289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (29802369491261016872068701632670879050222038792589234401186957209455978484002028942687016465603247105004808045819893455602184617804862459709569405424682329653063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4879173663246434473458289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29801775436662457481721786864180313251780097691868963778922181174304852452048588859210024985070965050433861119640602860630639654703806952326237822259332462411776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4879076406028256860438528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8346261393539844623929355072444818174001312073473299239765743635520219023087751354035186791261020796566221881430052386093986430791 : Int) * 4879173663246434473458289 * (29801775436662457481721786864180313251780097691868963778922181174304852452048588859210024985070965050433861119640602860630639654703806952326237822259332462411776 : Int) = (8346261393539844623929355072444818174001312073473299239765743635520219023087751354035186791261020796566221881430052386093986430791 : Int) * 29802369491261016872068701632670879050222038792589234401186957209455978484002028942687016465603247105004808045819893455602184617804862459709569405424682329653063 * (4879076406028256860438528 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogP6) / ((1 : Rat) - (q11EdgeS003G032082F00LogY ^ 2))) = N3.frac (8346261393539844623929355072444818174001312073473299239765743635520219023087751354035186791261020796566221881430052386093986430791) (29801775436662457481721786864180313251780097691868963778922181174304852452048588859210024985070965050433861119640602860630639654703806952326237822259332462411776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (29801775436662457481721786864180313251780097691868963778922181174304852452048588859210024985070965050433861119640602860630639654703806952326237822259332462411776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14900887718331228740860893432090156625890048845934481889461090587152426226024294429605012492535482525216930559820301430315319827351903476163118911129666231205888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8346261393539844623929355072444818174001312073473299239765743635520219023087751354035186791261020796566221881430052386093986430791 : Int) * (14900887718331228740860893432090156625890048845934481889461090587152426226024294429605012492535482525216930559820301430315319827351903476163118911129666231205888 : Int) = (8346261393539844623929355072444818174001312073473299239765743635520219023087751354035186791261020796566221881430052386093986430791 : Int) * 1 * 29801775436662457481721786864180313251780097691868963778922181174304852452048588859210024985070965050433861119640602860630639654703806952326237822259332462411776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogP6) / ((1 : Rat) - (q11EdgeS003G032082F00LogY ^ 2)))) = N3.frac (8346261393539844623929355072444818174001312073473299239765743635520219023087751354035186791261020796566221881430052386093986430791) (14900887718331228740860893432090156625890048845934481889461090587152426226024294429605012492535482525216930559820301430315319827351903476163118911129666231205888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G032082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G032082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G032082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G032082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((138671691901 : Int) * 1099511627776 - (1109373535207 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G032082F00LogUp - q11EdgeS003G032082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1109373535207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1109373535207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1109373535207 : Int) = (1 : Int) * 1099511627776 * (1109373535207 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G032082F00LogUp - q11EdgeS003G032082F00LogDown) / q11EdgeS003G032082F00LogDown) = N3.frac (1) (1109373535207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (14900887718331228740860893432090156625890048845934481889461090587152426226024294429605012492535482525216930559820301430315319827351903476163118911129666231205888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20998385918976104490860641246940894880262513846753133047064198749140899816841231165326278336018895574992809608664358316784050735829773096 : Int) * 14900887718331228740860893432090156625890048845934481889461090587152426226024294429605012492535482525216930559820301430315319827351903476163118911129666231205888 - (8346261393539844623929355072444818174001312073473299239765743635520219023087751354035186791261020796566221881430052386093986430791 : Int) * 2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295) * (819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840 : Int) = (7318052092996591968535404045983820870227322543940049936985345292679163655236782177684105439132441260291269536745153969150648578639540013724567694428216267466687 : Int) * 2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295 * 14900887718331228740860893432090156625890048845934481889461090587152426226024294429605012492535482525216930559820301430315319827351903476163118911129666231205888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogP6) / ((1 : Rat) - (q11EdgeS003G032082F00LogY ^ 2))))) = N3.frac (7318052092996591968535404045983820870227322543940049936985345292679163655236782177684105439132441260291269536745153969150648578639540013724567694428216267466687) (819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G032082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (78158266497442014765486635090347157900233524944915438072238920430506080859311694491221970280594972504323118285190255991682299662051648253342775355542339584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7318052092996591968535404045983820870227322543940049936985345292679163655236782177684105439132441260291269536745153969150648578639540013724567694428216267466687 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840) * (78158266497442014765486635090347157900233524944915438072238920430506080859311694491221970280594972504323118285190255991682299662051648253342775355542339584000000000000000000000 : Int) = (163223450013185678586736204758573898974328744094275150825436519260820792429832035040466436662558291196932313183743672610094228288341898043179857159857127191401734796237844546959 : Int) * 819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogP6) / ((1 : Rat) - (q11EdgeS003G032082F00LogY ^ 2))))) + ((q11EdgeS003G032082F00LogK : Rat) * L2.lo)) = N3.frac (163223450013185678586736204758573898974328744094275150825436519260820792429832035040466436662558291196932313183743672610094228288341898043179857159857127191401734796237844546959) (78158266497442014765486635090347157900233524944915438072238920430506080859311694491221970280594972504323118285190255991682299662051648253342775355542339584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (14900887718331228740860893432090156625890048845934481889461090587152426226024294429605012492535482525216930559820301430315319827351903476163118911129666231205888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20998385918976104490860641246940894880262513846753133047064198749140899816841231165326278336018895574992809608664358316784050735829773096 : Int) * 14900887718331228740860893432090156625890048845934481889461090587152426226024294429605012492535482525216930559820301430315319827351903476163118911129666231205888 + (8346261393539844623929355072444818174001312073473299239765743635520219023087751354035186791261020796566221881430052386093986430791 : Int) * 2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295) * (819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840 : Int) = (7318052092996591968535404046901909623516705452572278994954275291819307983318845094058337239039665352830922185689024516189360866261824420681873456898554774853697 : Int) * 2351609728623831069915669536335851331739290621979550969646258706205586132531788803127844303319129084689784433465519637924141164963368506295 * 14900887718331228740860893432090156625890048845934481889461090587152426226024294429605012492535482525216930559820301430315319827351903476163118911129666231205888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogP6) / ((1 : Rat) - (q11EdgeS003G032082F00LogY ^ 2))))) = N3.frac (7318052092996591968535404046901909623516705452572278994954275291819307983318845094058337239039665352830922185689024516189360866261824420681873456898554774853697) (819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1109373535207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7318052092996591968535404046901909623516705452572278994954275291819307983318845094058337239039665352830922185689024516189360866261824420681873456898554774853697 : Int) * 1109373535207 + (1 : Int) * 819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840) * (819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840 : Int) = (7318052093735341180139137224064258616358284617254394653533780311825398576738421025796679974751707321451580556976433042600280713651443447509211241403854532810817 : Int) * 819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840 * 1109373535207 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogP6) / ((1 : Rat) - (q11EdgeS003G032082F00LogY ^ 2))))) + ((q11EdgeS003G032082F00LogUp - q11EdgeS003G032082F00LogDown) / q11EdgeS003G032082F00LogDown)) = N3.frac (7318052093735341180139137224064258616358284617254394653533780311825398576738421025796679974751707321451580556976433042600280713651443447509211241403854532810817) (819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G032082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (78158266497442014765486635090347157900233524944915438072238920430506080859311694491221970280594972504323118285190255991682299662051648253342775355542339584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7318052093735341180139137224064258616358284617254394653533780311825398576738421025796679974751707321451580556976433042600280713651443447509211241403854532810817 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840) * (78158266497442014765486635090347157900233524944915438072238920430506080859311694491221970280594972504323118285190255991682299662051648253342775355542339584000000000000000000000 : Int) = (163223450013256131201907864194952863445036924473151762588419869354540792165975406507579237724466371740645419156176727886021812524237269782547024758437363849394197395070584846961 : Int) * 819548824508217580747349138764958614423952686526396503920359982293383442431336193628275687089451538886931180790116578667342590504354691188971540112131642716323840 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogP6) / ((1 : Rat) - (q11EdgeS003G032082F00LogY ^ 2))))) + ((q11EdgeS003G032082F00LogUp - q11EdgeS003G032082F00LogDown) / q11EdgeS003G032082F00LogDown)) + ((q11EdgeS003G032082F00LogK : Rat) * L2.hi)) = N3.frac (163223450013256131201907864194952863445036924473151762588419869354540792165975406507579237724466371740645419156176727886021812524237269782547024758437363849394197395070584846961) (78158266497442014765486635090347157900233524944915438072238920430506080859311694491221970280594972504323118285190255991682299662051648253342775355542339584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (78158266497442014765486635090347157900233524944915438072238920430506080859311694491221970280594972504323118285190255991682299662051648253342775355542339584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2296188097020 : Int) * 78158266497442014765486635090347157900233524944915438072238920430506080859311694491221970280594972504323118285190255991682299662051648253342775355542339584000000000000000000000 ≤ (163223450013185678586736204758573898974328744094275150825436519260820792429832035040466436662558291196932313183743672610094228288341898043179857159857127191401734796237844546959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68953544075973494864628483548497599170137814989673324117688822469672988783328772129506238343134347887650898877498904633583289680559683561559522389614097281732138680535360733184 rfl
  have hInt114 : (163223450013185678586736204758573898974328744094275150825436519260820792429832035040466436662558291196932313183743672610094228288341898043179857159857127191401734796237844546959 : Int) * 1099511627776 < ((2296188097020 : Int)+1) * 78158266497442014765486635090347157900233524944915438072238920430506080859311694491221970280594972504323118285190255991682299662051648253342775355542339584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9204722421468519900858151541849558730095709955242113954550097960833092075982922361715731937460624616672219407691351358099009981491964691783252965928242302267861319464639266815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogP6) / ((1 : Rat) - (q11EdgeS003G032082F00LogY ^ 2))))) + ((q11EdgeS003G032082F00LogK : Rat) * L2.lo))) = N3.frac (2296188097020) 1099511627776 := root129_rdn_cert (2296188097020 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (78158266497442014765486635090347157900233524944915438072238920430506080859311694491221970280594972504323118285190255991682299662051648253342775355542339584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2296188097022 : Int)-1) * 78158266497442014765486635090347157900233524944915438072238920430506080859311694491221970280594972504323118285190255991682299662051648253342775355542339584000000000000000000000 < (163223450013256131201907864194952863445036924473151762588419869354540792165975406507579237724466371740645419156176727886021812524237269782547024758437363849394197395070584846961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68258747166998860655287784851772121127552095818170249577208967092455770241846224223699255168251646277983770216431620150578339994730901753777701406670510079117703498408956788735 rfl
  have hInt118 : (163223450013256131201907864194952863445036924473151762588419869354540792165975406507579237724466371740645419156176727886021812524237269782547024758437363849394197395070584846961 : Int) * 1099511627776 ≤ (2296188097022 : Int) * 78158266497442014765486635090347157900233524944915438072238920430506080859311694491221970280594972504323118285190255991682299662051648253342775355542339584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9899519330443154110198850238575036772681429126745188495029953338050310617465470267522715112343326226339348068758635841103959667320746499565073948871829504882296501591043211264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogP6) / ((1 : Rat) - (q11EdgeS003G032082F00LogY ^ 2))))) + ((q11EdgeS003G032082F00LogUp - q11EdgeS003G032082F00LogDown) / q11EdgeS003G032082F00LogDown)) + ((q11EdgeS003G032082F00LogK : Rat) * L2.hi))) = N3.frac (2296188097022) 1099511627776 := root129_rup_cert (2296188097022 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G032082F00LogPositive.lo = N3.frac (574047024255) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G032082F00LogPositive.hi = N3.frac (1148094048511) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2296188097020 : Int) * 274877906944 = (574047024255 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogP6) / ((1 : Rat) - (q11EdgeS003G032082F00LogY ^ 2))))) + ((q11EdgeS003G032082F00LogK : Rat) * L2.lo))) = q11EdgeS003G032082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2296188097022 : Int) * 549755813888 = (1148094048511 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082F00LogY * q11EdgeS003G032082F00LogP6) / ((1 : Rat) - (q11EdgeS003G032082F00LogY ^ 2))))) + ((q11EdgeS003G032082F00LogUp - q11EdgeS003G032082F00LogDown) / q11EdgeS003G032082F00LogDown)) + ((q11EdgeS003G032082F00LogK : Rat) * L2.hi))) = q11EdgeS003G032082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G032082F00LogValue : QI := ⟨((574047024255 : Rat) / 274877906944), ((1148094048511 : Rat) / 549755813888)⟩
theorem q11EdgeS003G032082F00LogValue_exact : logI q11EdgeS003G032082F00LogArgument = q11EdgeS003G032082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082F00LogArgument q11EdgeS003G032082F00LogK q11EdgeS003G032082F00LogPositive q11EdgeS003G032082F00LogValue q11EdgeS003G032082F00LogK_exact q11EdgeS003G032082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F00LogArgument = N3.frac (13663465207601894938216399516271514471434761) (1692750276922759972597369339463394025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt7 : (0 : Int) * 1692750276922759972597369339463394025000000 < (13663465207601894938216399516271514471434761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13663465207601894938216399516271514471434760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082F00LogPositive.lo = N3.frac (574047024255) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G032082F00LogPositive.hi = N3.frac (1148094048511) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G032082F00LogValue.lo = N3.frac (574047024255) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G032082F00LogValue.hi = N3.frac (1148094048511) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (574047024255 : Int) * 274877906944 = (574047024255 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G032082F00LogPositive.lo = q11EdgeS003G032082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1148094048511 : Int) * 549755813888 = (1148094048511 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G032082F00LogPositive.hi = q11EdgeS003G032082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082F00AtanMagnitude : Rat := ((3650859867608119421181 : Rat) / 578521766825000000000)
def q11EdgeS003G032082F00AtanReduced : Rat := ((578521766825000000000 : Rat) / 3650859867608119421181)
def q11EdgeS003G032082F00AtanRatio : Rat := ((-1336772800308119421181 : Rat) / 15181961237257477684724)
def q11EdgeS003G032082F00AtanDown : Rat := ((-96812079459 : Rat) / 1099511627776)
def q11EdgeS003G032082F00AtanUp : Rat := ((-48406039729 : Rat) / 549755813888)
def q11EdgeS003G032082F00AtanIndex : Nat := 1
theorem q11EdgeS003G032082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082F00AtanArgument = q11EdgeS003G032082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082F00AtanArgument = N3.frac (3650859867608119421181) (578521766825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (0 : Int) * 578521766825000000000 ≤ (3650859867608119421181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3650859867608119421181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082F00AtanMagnitude = N3.frac (3650859867608119421181) (578521766825000000000) := rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3650859867608119421181 : Int) * 578521766825000000000 = (3650859867608119421181 : Int) * 578521766825000000000 := rfl
  have hBridge11 : q11EdgeS003G032082F00AtanArgument = q11EdgeS003G032082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082F00AtanMagnitude = q11EdgeS003G032082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G032082F00AtanMagnitude = N3.frac (3650859867608119421181) (578521766825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (1 : Int) * 578521766825000000000 < (3650859867608119421181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3072338100783119421180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3650859867608119421181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3650859867608119421181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 578521766825000000000 * (3650859867608119421181 : Int) = (578521766825000000000 : Int) * 1 * (3650859867608119421181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082F00AtanMagnitude) = N3.frac (578521766825000000000) (3650859867608119421181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082F00AtanReduced = N3.frac (578521766825000000000) (3650859867608119421181) := rfl
  have hInt14 : (3650859867608119421181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3650859867608119421181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (578521766825000000000 : Int) * 3650859867608119421181 = (578521766825000000000 : Int) * 3650859867608119421181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082F00AtanMagnitude) = q11EdgeS003G032082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082F00AtanIndex_exact : atIdx q11EdgeS003G032082F00AtanReduced = q11EdgeS003G032082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G032082F00AtanReduced = N3.frac (578521766825000000000) (3650859867608119421181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3650859867608119421181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3650859867608119421180 rfl
  have hInt12 : (1 : Int) * 3650859867608119421181 ≤ (578521766825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 977314266991880578819 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3650859867608119421181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3650859867608119421180 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (578521766825000000000 : Int) * 8 < (3 : Int) * 3650859867608119421181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6324405468224358263542 rfl
  have hBridge25 : q11EdgeS003G032082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G032082F00AtanIndex]
theorem q11EdgeS003G032082F00AtanRatio_exact : (q11EdgeS003G032082F00AtanReduced - (q11EdgeS003G032082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082F00AtanReduced * ((q11EdgeS003G032082F00AtanIndex : Rat) / 4)) = q11EdgeS003G032082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G032082F00AtanReduced = N3.frac (578521766825000000000) (3650859867608119421181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G032082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G032082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G032082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3650859867608119421181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14603439470432477684724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((578521766825000000000 : Int) * 4 - (1 : Int) * 3650859867608119421181) * (14603439470432477684724 : Int) = (-1336772800308119421181 : Int) * 3650859867608119421181 * 4 := rfl
  have hBridge16 : (q11EdgeS003G032082F00AtanReduced - ((q11EdgeS003G032082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1336772800308119421181) (14603439470432477684724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3650859867608119421181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3650859867608119421181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578521766825000000000 : Int) * (1 : Int) * (3650859867608119421181 : Int) = (144630441706250000000 : Int) * 3650859867608119421181 * 4 := rfl
  have hBridge22 : (q11EdgeS003G032082F00AtanReduced * ((q11EdgeS003G032082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (144630441706250000000) (3650859867608119421181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3650859867608119421181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3650859867608119421181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3650859867608119421181 + (144630441706250000000 : Int) * 1) * (3650859867608119421181 : Int) = (3795490309314369421181 : Int) * 1 * 3650859867608119421181 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082F00AtanReduced * ((q11EdgeS003G032082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3795490309314369421181) (3650859867608119421181) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14603439470432477684724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3650859867608119421181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15181961237257477684724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3795490309314369421181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1336772800308119421181 : Int) * 3650859867608119421181 * (15181961237257477684724 : Int) = (-1336772800308119421181 : Int) * 14603439470432477684724 * (3795490309314369421181 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082F00AtanReduced - ((q11EdgeS003G032082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082F00AtanReduced * ((q11EdgeS003G032082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1336772800308119421181) (15181961237257477684724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082F00AtanRatio = N3.frac (-1336772800308119421181) (15181961237257477684724) := rfl
  have hInt35 : (15181961237257477684724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15181961237257477684724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1336772800308119421181 : Int) * 15181961237257477684724 = (-1336772800308119421181 : Int) * 15181961237257477684724 := rfl
  have hBridge38 : ((q11EdgeS003G032082F00AtanReduced - ((q11EdgeS003G032082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082F00AtanReduced * ((q11EdgeS003G032082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082F00AtanDown_exact : rdn q11EdgeS003G032082F00AtanRatio = q11EdgeS003G032082F00AtanDown := by
  have hBridge1 : q11EdgeS003G032082F00AtanRatio = N3.frac (-1336772800308119421181) (15181961237257477684724) := rfl
  have hInt2 : 0 < (15181961237257477684724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-96812079459 : Int) * 15181961237257477684724 ≤ (-1336772800308119421181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11366701723298996160860 rfl
  have hInt4 : (-1336772800308119421181 : Int) * 1099511627776 < ((-96812079459 : Int)+1) * 15181961237257477684724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3815259513958481523863 rfl
  have hBridge5 : (rdn q11EdgeS003G032082F00AtanRatio) = N3.frac (-96812079459) 1099511627776 := root129_rdn_cert (-96812079459 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96812079459 : Int) * 1099511627776 = (-96812079459 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082F00AtanRatio) = q11EdgeS003G032082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082F00AtanUp_exact : rup q11EdgeS003G032082F00AtanRatio = q11EdgeS003G032082F00AtanUp := by
  have hBridge1 : q11EdgeS003G032082F00AtanRatio = N3.frac (-1336772800308119421181) (15181961237257477684724) := rfl
  have hInt2 : 0 < (15181961237257477684724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-96812079458 : Int)-1) * 15181961237257477684724 < (-1336772800308119421181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11366701723298996160859 rfl
  have hInt4 : (-1336772800308119421181 : Int) * 1099511627776 ≤ (-96812079458 : Int) * 15181961237257477684724 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3815259513958481523864 rfl
  have hBridge5 : (rup q11EdgeS003G032082F00AtanRatio) = N3.frac (-96812079458) 1099511627776 := root129_rup_cert (-96812079458 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082F00AtanUp = N3.frac (-48406039729) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96812079458 : Int) * 549755813888 = (-48406039729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082F00AtanRatio) = q11EdgeS003G032082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082F00AtanH0 : Rat := ((991608892690191156191017992474128378907110201853826365767255294915886374889287728146730468810961519559623769868780269408037 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G032082F00AtanH1 : Rat := ((818550725631585012566032000086603198939474558696460397665158159194405158218391583945952377863459849 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G032082F00AtanH2 : Rat := ((135298345947669849284465809259694686785682337172478956785524474262732448277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G032082F00AtanH3 : Rat := ((15980192045430896674763482311837240803104140794295 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G032082F00AtanH4 : Rat := ((13213830807198339354173807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G032082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082F00AtanP1 : Rat := ((9372578729175729732681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G032082F00AtanP2 : Rat := ((87845232034597336950188474423846135719447761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G032082F00AtanP3 : Rat := ((823336353226973411522122435691631926436012883297129169653473977241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G032082F00AtanP4 : Rat := ((7716784791212246183139933683022536977953310221341877843292859058921959186112550807913121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G032082F00AtanP5 : Rat := ((72326172991742673228925315287664401622514755546921338906658519267759323269985211017994633645656812332802407401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G032082F00AtanP6 : Rat := ((677882750545091530792701859581641267510109793241674043135986302994239395173572746671912903466446335355612512674514724389170985972081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G032082F00AtanH6_exact : hsum (-q11EdgeS003G032082F00AtanDown ^ 2) 6 0 = q11EdgeS003G032082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96812079459 : Int) * (-96812079459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00AtanDown ^ 2) = (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) := pow_two q11EdgeS003G032082F00AtanDown
  have hBridge8 : (q11EdgeS003G032082F00AtanDown ^ 2) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F00AtanDown ^ 2)) = N3.frac (-9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082F00AtanH5_exact : hsum (-q11EdgeS003G032082F00AtanDown ^ 2) 5 1 = q11EdgeS003G032082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96812079459 : Int) * (-96812079459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00AtanDown ^ 2) = (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) := pow_two q11EdgeS003G032082F00AtanDown
  have hBridge8 : (q11EdgeS003G032082F00AtanDown ^ 2) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F00AtanDown ^ 2)) = N3.frac (-9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9372578729175729732681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH6)) = q11EdgeS003G032082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F00AtanDown ^ 2) 5 0 q11EdgeS003G032082F00AtanH6 q11EdgeS003G032082F00AtanH5 q11EdgeS003G032082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d996755304b91309 : q11EdgeS003G032082F00AtanH4 = N3.frac (13213830807198339354173807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanH4_exact : hsum (-q11EdgeS003G032082F00AtanDown ^ 2) 4 2 = q11EdgeS003G032082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96812079459 : Int) * (-96812079459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00AtanDown ^ 2) = (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) := pow_two q11EdgeS003G032082F00AtanDown
  have hBridge8 : (q11EdgeS003G032082F00AtanDown ^ 2) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F00AtanDown ^ 2)) = N3.frac (-9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F00AtanH4 = N3.frac (13213830807198339354173807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d996755304b91309
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9372578729175729732681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9372578729175729732681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH5) = N3.frac (-9372578729175729732681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9372578729175729732681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13213830807198339354173807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH5)) = N3.frac (13213830807198339354173807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13213830807198339354173807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13213830807198339354173807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH5)) = q11EdgeS003G032082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F00AtanDown ^ 2) 4 1 q11EdgeS003G032082F00AtanH5 q11EdgeS003G032082F00AtanH4 q11EdgeS003G032082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5f23454d696c3053 : q11EdgeS003G032082F00AtanH3 = N3.frac (15980192045430896674763482311837240803104140794295) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanH3_exact : hsum (-q11EdgeS003G032082F00AtanDown ^ 2) 3 3 = q11EdgeS003G032082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96812079459 : Int) * (-96812079459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00AtanDown ^ 2) = (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) := pow_two q11EdgeS003G032082F00AtanDown
  have hBridge8 : (q11EdgeS003G032082F00AtanDown ^ 2) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F00AtanDown ^ 2)) = N3.frac (-9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F00AtanH3 = N3.frac (15980192045430896674763482311837240803104140794295) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f23454d696c3053
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F00AtanH4 = N3.frac (13213830807198339354173807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d996755304b91309
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9372578729175729732681 : Int) * (13213830807198339354173807 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13760852172719346496721549720267487587302454063 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH4) = N3.frac (-13760852172719346496721549720267487587302454063) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13760852172719346496721549720267487587302454063 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15980192045430896674763482311837240803104140794295 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH4)) = N3.frac (15980192045430896674763482311837240803104140794295) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15980192045430896674763482311837240803104140794295 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15980192045430896674763482311837240803104140794295 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH4)) = q11EdgeS003G032082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F00AtanDown ^ 2) 3 2 q11EdgeS003G032082F00AtanH4 q11EdgeS003G032082F00AtanH3 q11EdgeS003G032082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2742ea2336f8409c : q11EdgeS003G032082F00AtanH2 = N3.frac (135298345947669849284465809259694686785682337172478956785524474262732448277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanH2_exact : hsum (-q11EdgeS003G032082F00AtanDown ^ 2) 2 4 = q11EdgeS003G032082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96812079459 : Int) * (-96812079459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00AtanDown ^ 2) = (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) := pow_two q11EdgeS003G032082F00AtanDown
  have hBridge8 : (q11EdgeS003G032082F00AtanDown ^ 2) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F00AtanDown ^ 2)) = N3.frac (-9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F00AtanH2 = N3.frac (135298345947669849284465809259694686785682337172478956785524474262732448277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2742ea2336f8409c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F00AtanH3 = N3.frac (15980192045430896674763482311837240803104140794295) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f23454d696c3053
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9372578729175729732681 : Int) * (15980192045430896674763482311837240803104140794295 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-149775608053148818689619659502007786606784577388740597967840647359854895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH3) = N3.frac (-149775608053148818689619659502007786606784577388740597967840647359854895) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-149775608053148818689619659502007786606784577388740597967840647359854895 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135298345947669849284465809259694686785682337172478956785524474262732448277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH3)) = N3.frac (135298345947669849284465809259694686785682337172478956785524474262732448277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135298345947669849284465809259694686785682337172478956785524474262732448277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135298345947669849284465809259694686785682337172478956785524474262732448277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH3)) = q11EdgeS003G032082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F00AtanDown ^ 2) 2 3 q11EdgeS003G032082F00AtanH3 q11EdgeS003G032082F00AtanH2 q11EdgeS003G032082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_153abd7a0385620d : q11EdgeS003G032082F00AtanH1 = N3.frac (818550725631585012566032000086603198939474558696460397665158159194405158218391583945952377863459849) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanH1_exact : hsum (-q11EdgeS003G032082F00AtanDown ^ 2) 1 5 = q11EdgeS003G032082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96812079459 : Int) * (-96812079459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00AtanDown ^ 2) = (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) := pow_two q11EdgeS003G032082F00AtanDown
  have hBridge8 : (q11EdgeS003G032082F00AtanDown ^ 2) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F00AtanDown ^ 2)) = N3.frac (-9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F00AtanH1 = N3.frac (818550725631585012566032000086603198939474558696460397665158159194405158218391583945952377863459849) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_153abd7a0385620d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F00AtanH2 = N3.frac (135298345947669849284465809259694686785682337172478956785524474262732448277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2742ea2336f8409c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9372578729175729732681 : Int) * (135298345947669849284465809259694686785682337172478956785524474262732448277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1268094399321789718683785596224788394188894136950306254817619939049812069051675937629341869040637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH2) = N3.frac (-1268094399321789718683785596224788394188894136950306254817619939049812069051675937629341869040637) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1268094399321789718683785596224788394188894136950306254817619939049812069051675937629341869040637 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818550725631585012566032000086603198939474558696460397665158159194405158218391583945952377863459849 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH2)) = N3.frac (818550725631585012566032000086603198939474558696460397665158159194405158218391583945952377863459849) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818550725631585012566032000086603198939474558696460397665158159194405158218391583945952377863459849 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818550725631585012566032000086603198939474558696460397665158159194405158218391583945952377863459849 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH2)) = q11EdgeS003G032082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F00AtanDown ^ 2) 1 4 q11EdgeS003G032082F00AtanH2 q11EdgeS003G032082F00AtanH1 q11EdgeS003G032082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_667b1c29b5be9806 : q11EdgeS003G032082F00AtanH0 = N3.frac (991608892690191156191017992474128378907110201853826365767255294915886374889287728146730468810961519559623769868780269408037) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanH0_exact : hsum (-q11EdgeS003G032082F00AtanDown ^ 2) 0 6 = q11EdgeS003G032082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96812079459 : Int) * (-96812079459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F00AtanDown ^ 2) = (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) := pow_two q11EdgeS003G032082F00AtanDown
  have hBridge8 : (q11EdgeS003G032082F00AtanDown ^ 2) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F00AtanDown ^ 2)) = N3.frac (-9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F00AtanH0 = N3.frac (991608892690191156191017992474128378907110201853826365767255294915886374889287728146730468810961519559623769868780269408037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_667b1c29b5be9806
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F00AtanH1 = N3.frac (818550725631585012566032000086603198939474558696460397665158159194405158218391583945952377863459849) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_153abd7a0385620d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9372578729175729732681 : Int) * (818550725631585012566032000086603198939474558696460397665158159194405158218391583945952377863459849 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2557310373268650826510888747031192709826528385424686672548557352262959587196131785682992201891545543198951340727515541723 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH1) = N3.frac (-2557310373268650826510888747031192709826528385424686672548557352262959587196131785682992201891545543198951340727515541723) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2557310373268650826510888747031192709826528385424686672548557352262959587196131785682992201891545543198951340727515541723 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991608892690191156191017992474128378907110201853826365767255294915886374889287728146730468810961519559623769868780269408037 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH1)) = N3.frac (991608892690191156191017992474128378907110201853826365767255294915886374889287728146730468810961519559623769868780269408037) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991608892690191156191017992474128378907110201853826365767255294915886374889287728146730468810961519559623769868780269408037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991608892690191156191017992474128378907110201853826365767255294915886374889287728146730468810961519559623769868780269408037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082F00AtanDown ^ 2)) * q11EdgeS003G032082F00AtanH1)) = q11EdgeS003G032082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F00AtanDown ^ 2) 0 5 q11EdgeS003G032082F00AtanH1 q11EdgeS003G032082F00AtanH0 q11EdgeS003G032082F00AtanH1_exact hBridge33
theorem q11EdgeS003G032082F00AtanP0_exact : (q11EdgeS003G032082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G032082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_40772411a1bc3bd4 : q11EdgeS003G032082F00AtanP1 = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanP1_exact : (q11EdgeS003G032082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G032082F00AtanP1 = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_40772411a1bc3bd4
  have hBridge2 : q11EdgeS003G032082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96812079459 : Int) * (-96812079459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F00AtanDown ^ 2) = (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) := pow_two q11EdgeS003G032082F00AtanDown
  have hBridge10 : (q11EdgeS003G032082F00AtanDown ^ 2) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9372578729175729732681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F00AtanP0 * (q11EdgeS003G032082F00AtanDown ^ 2)) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9372578729175729732681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9372578729175729732681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F00AtanP0 * (q11EdgeS003G032082F00AtanDown ^ 2)) = q11EdgeS003G032082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F00AtanDown ^ 2) 0 q11EdgeS003G032082F00AtanP0 q11EdgeS003G032082F00AtanP1 q11EdgeS003G032082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2dfe1f8d22eaffde : q11EdgeS003G032082F00AtanP2 = N3.frac (87845232034597336950188474423846135719447761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanP2_exact : (q11EdgeS003G032082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G032082F00AtanP2 = N3.frac (87845232034597336950188474423846135719447761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2dfe1f8d22eaffde
  have hBridge2 : q11EdgeS003G032082F00AtanP1 = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_40772411a1bc3bd4
  have hBridge3 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96812079459 : Int) * (-96812079459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F00AtanDown ^ 2) = (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) := pow_two q11EdgeS003G032082F00AtanDown
  have hBridge10 : (q11EdgeS003G032082F00AtanDown ^ 2) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9372578729175729732681 : Int) * (9372578729175729732681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (87845232034597336950188474423846135719447761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F00AtanP1 * (q11EdgeS003G032082F00AtanDown ^ 2)) = N3.frac (87845232034597336950188474423846135719447761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87845232034597336950188474423846135719447761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (87845232034597336950188474423846135719447761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F00AtanP1 * (q11EdgeS003G032082F00AtanDown ^ 2)) = q11EdgeS003G032082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F00AtanDown ^ 2) 1 q11EdgeS003G032082F00AtanP1 q11EdgeS003G032082F00AtanP2 q11EdgeS003G032082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a537c36d90a3bf6 : q11EdgeS003G032082F00AtanP3 = N3.frac (823336353226973411522122435691631926436012883297129169653473977241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanP3_exact : (q11EdgeS003G032082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G032082F00AtanP3 = N3.frac (823336353226973411522122435691631926436012883297129169653473977241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a537c36d90a3bf6
  have hBridge2 : q11EdgeS003G032082F00AtanP2 = N3.frac (87845232034597336950188474423846135719447761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2dfe1f8d22eaffde
  have hBridge3 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96812079459 : Int) * (-96812079459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F00AtanDown ^ 2) = (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) := pow_two q11EdgeS003G032082F00AtanDown
  have hBridge10 : (q11EdgeS003G032082F00AtanDown ^ 2) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87845232034597336950188474423846135719447761 : Int) * (9372578729175729732681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (823336353226973411522122435691631926436012883297129169653473977241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F00AtanP2 * (q11EdgeS003G032082F00AtanDown ^ 2)) = N3.frac (823336353226973411522122435691631926436012883297129169653473977241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (823336353226973411522122435691631926436012883297129169653473977241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (823336353226973411522122435691631926436012883297129169653473977241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F00AtanP2 * (q11EdgeS003G032082F00AtanDown ^ 2)) = q11EdgeS003G032082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F00AtanDown ^ 2) 2 q11EdgeS003G032082F00AtanP2 q11EdgeS003G032082F00AtanP3 q11EdgeS003G032082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c88830f106375c17 : q11EdgeS003G032082F00AtanP4 = N3.frac (7716784791212246183139933683022536977953310221341877843292859058921959186112550807913121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanP4_exact : (q11EdgeS003G032082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G032082F00AtanP4 = N3.frac (7716784791212246183139933683022536977953310221341877843292859058921959186112550807913121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c88830f106375c17
  have hBridge2 : q11EdgeS003G032082F00AtanP3 = N3.frac (823336353226973411522122435691631926436012883297129169653473977241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a537c36d90a3bf6
  have hBridge3 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96812079459 : Int) * (-96812079459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F00AtanDown ^ 2) = (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) := pow_two q11EdgeS003G032082F00AtanDown
  have hBridge10 : (q11EdgeS003G032082F00AtanDown ^ 2) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (823336353226973411522122435691631926436012883297129169653473977241 : Int) * (9372578729175729732681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7716784791212246183139933683022536977953310221341877843292859058921959186112550807913121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F00AtanP3 * (q11EdgeS003G032082F00AtanDown ^ 2)) = N3.frac (7716784791212246183139933683022536977953310221341877843292859058921959186112550807913121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7716784791212246183139933683022536977953310221341877843292859058921959186112550807913121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7716784791212246183139933683022536977953310221341877843292859058921959186112550807913121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F00AtanP3 * (q11EdgeS003G032082F00AtanDown ^ 2)) = q11EdgeS003G032082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F00AtanDown ^ 2) 3 q11EdgeS003G032082F00AtanP3 q11EdgeS003G032082F00AtanP4 q11EdgeS003G032082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2fe346d3fdad4e81 : q11EdgeS003G032082F00AtanP5 = N3.frac (72326172991742673228925315287664401622514755546921338906658519267759323269985211017994633645656812332802407401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanP5_exact : (q11EdgeS003G032082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G032082F00AtanP5 = N3.frac (72326172991742673228925315287664401622514755546921338906658519267759323269985211017994633645656812332802407401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2fe346d3fdad4e81
  have hBridge2 : q11EdgeS003G032082F00AtanP4 = N3.frac (7716784791212246183139933683022536977953310221341877843292859058921959186112550807913121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c88830f106375c17
  have hBridge3 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96812079459 : Int) * (-96812079459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F00AtanDown ^ 2) = (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) := pow_two q11EdgeS003G032082F00AtanDown
  have hBridge10 : (q11EdgeS003G032082F00AtanDown ^ 2) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7716784791212246183139933683022536977953310221341877843292859058921959186112550807913121 : Int) * (9372578729175729732681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (72326172991742673228925315287664401622514755546921338906658519267759323269985211017994633645656812332802407401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F00AtanP4 * (q11EdgeS003G032082F00AtanDown ^ 2)) = N3.frac (72326172991742673228925315287664401622514755546921338906658519267759323269985211017994633645656812332802407401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72326172991742673228925315287664401622514755546921338906658519267759323269985211017994633645656812332802407401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (72326172991742673228925315287664401622514755546921338906658519267759323269985211017994633645656812332802407401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F00AtanP4 * (q11EdgeS003G032082F00AtanDown ^ 2)) = q11EdgeS003G032082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F00AtanDown ^ 2) 4 q11EdgeS003G032082F00AtanP4 q11EdgeS003G032082F00AtanP5 q11EdgeS003G032082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dd35cef186e395c5 : q11EdgeS003G032082F00AtanP6 = N3.frac (677882750545091530792701859581641267510109793241674043135986302994239395173572746671912903466446335355612512674514724389170985972081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanP6_exact : (q11EdgeS003G032082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G032082F00AtanP6 = N3.frac (677882750545091530792701859581641267510109793241674043135986302994239395173572746671912903466446335355612512674514724389170985972081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dd35cef186e395c5
  have hBridge2 : q11EdgeS003G032082F00AtanP5 = N3.frac (72326172991742673228925315287664401622514755546921338906658519267759323269985211017994633645656812332802407401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2fe346d3fdad4e81
  have hBridge3 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96812079459 : Int) * (-96812079459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9372578729175729732681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F00AtanDown ^ 2) = (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanDown) := pow_two q11EdgeS003G032082F00AtanDown
  have hBridge10 : (q11EdgeS003G032082F00AtanDown ^ 2) = N3.frac (9372578729175729732681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72326172991742673228925315287664401622514755546921338906658519267759323269985211017994633645656812332802407401 : Int) * (9372578729175729732681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (677882750545091530792701859581641267510109793241674043135986302994239395173572746671912903466446335355612512674514724389170985972081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F00AtanP5 * (q11EdgeS003G032082F00AtanDown ^ 2)) = N3.frac (677882750545091530792701859581641267510109793241674043135986302994239395173572746671912903466446335355612512674514724389170985972081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (677882750545091530792701859581641267510109793241674043135986302994239395173572746671912903466446335355612512674514724389170985972081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (677882750545091530792701859581641267510109793241674043135986302994239395173572746671912903466446335355612512674514724389170985972081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F00AtanP5 * (q11EdgeS003G032082F00AtanDown ^ 2)) = q11EdgeS003G032082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F00AtanDown ^ 2) 5 q11EdgeS003G032082F00AtanP5 q11EdgeS003G032082F00AtanP6 q11EdgeS003G032082F00AtanP5_exact hBridge19
def q11EdgeS003G032082F00AtanSeries : QI := ⟨((-1508735005280210755545038179080407243183445544201700664261186419983507146344591074946113069167834239628913273742791826021724768383391626194292248166773586900019 : Rat) / (5005 * 2 ^ 520)), ((-1508735005264535871076900202167174370180111668356965307444368611576793286409045072648782636979229364638523777257784610903371160217441500047832949109117364751309 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G032082F00AtanShifted : QI := ⟨((257472200454843721811657394294440436032900005493483893888183356208875679763905330594414858889785303974337140245259098293979862154134213305489233436526570906739857373811302461 : Rat) / (477313995361328125 * 2 ^ 520)), ((257472200456338595287923901367097694507900223822354450707074054840537200102876019596504748017660645726509887617554267663297391470508466372595012570093885431485029207955611587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G032082F00AtanPositive : QI := ⟨((2316013686039272174709072612840168800706481199947859611280457314789753594806535275137784801726771282216454204159984965048950299136128433117083184316418886140013295206727278653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2316013686040767048193530779909086154211189425493041234977770160141637884781187900788535265680149322042222334938325709571537922379531905261889529634492278860874421681164001219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G032082F00AtanValue : QI := ⟨((777157492819 : Rat) / 549755813888), ((194289373205 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_e212c2a8a56457b9 : q11EdgeS003G032082F00AtanSeries.lo = N3.frac (-1508735005280210755545038179080407243183445544201700664261186419983507146344591074946113069167834239628913273742791826021724768383391626194292248166773586900019) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38714fb6e02db848 : q11EdgeS003G032082F00AtanSeries.hi = N3.frac (-1508735005264535871076900202167174370180111668356965307444368611576793286409045072648782636979229364638523777257784610903371160217441500047832949109117364751309) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanSeries_exact : atser q11EdgeS003G032082F00AtanRatio = q11EdgeS003G032082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082F00AtanRatio q11EdgeS003G032082F00AtanDown q11EdgeS003G032082F00AtanUp q11EdgeS003G032082F00AtanH0 q11EdgeS003G032082F00AtanP6 q11EdgeS003G032082F00AtanSeries
    q11EdgeS003G032082F00AtanDown_exact q11EdgeS003G032082F00AtanUp_exact q11EdgeS003G032082F00AtanH0_exact q11EdgeS003G032082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F00AtanDown = N3.frac (-96812079459) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082F00AtanUp = N3.frac (-48406039729) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G032082F00AtanH0 = N3.frac (991608892690191156191017992474128378907110201853826365767255294915886374889287728146730468810961519559623769868780269408037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_667b1c29b5be9806
  have hBridge7 : q11EdgeS003G032082F00AtanP6 = N3.frac (677882750545091530792701859581641267510109793241674043135986302994239395173572746671912903466446335355612512674514724389170985972081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dd35cef186e395c5
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-96812079459 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96812079458 rfl
  have hBridge11 : q11EdgeS003G032082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-96812079459 : Int) * (991608892690191156191017992474128378907110201853826365767255294915886374889287728146730468810961519559623769868780269408037 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-95999718911373790483063913669503980620522012441942167225848717111735270447197185865254860957583127881797679096681485445342304937211983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanH0) = N3.frac (-95999718911373790483063913669503980620522012441942167225848717111735270447197185865254860957583127881797679096681485445342304937211983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G032082F00AtanDown) = N3.frac (96812079459) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-96812079459) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (96812079459 : Int) * (677882750545091530792701859581641267510109793241674043135986302994239395173572746671912903466446335355612512674514724389170985972081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (65627238709656876841530997687114914887822224389127008654258899507813953944812025847718109813920999158806919598659764101829906733066480127584179 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G032082F00AtanDown) * q11EdgeS003G032082F00AtanP6) = N3.frac (65627238709656876841530997687114914887822224389127008654258899507813953944812025847718109813920999158806919598659764101829906733066480127584179) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (65627238709656876841530997687114914887822224389127008654258899507813953944812025847718109813920999158806919598659764101829906733066480127584179 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (65627238709656876841530997687114914887822224389127008654258899507813953944812025847718109813920999158806919598659764101829906733066480127584179 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G032082F00AtanDown) * q11EdgeS003G032082F00AtanP6) / (13 : Rat)) = N3.frac (65627238709656876841530997687114914887822224389127008654258899507813953944812025847718109813920999158806919598659764101829906733066480127584179) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-95999718911373790483063913669503980620522012441942167225848717111735270447197185865254860957583127881797679096681485445342304937211983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (65627238709656876841530997687114914887822224389127008654258899507813953944812025847718109813920999158806919598659764101829906733066480127584179 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1508735005280210755545038179080407243183445544201700664261186419983507146344591074946113069167834239628913273742791826021724768383391626194292248166773586900019 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanH0) - (((-q11EdgeS003G032082F00AtanDown) * q11EdgeS003G032082F00AtanP6) / (13 : Rat))) = N3.frac (-1508735005280210755545038179080407243183445544201700664261186419983507146344591074946113069167834239628913273742791826021724768383391626194292248166773586900019) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-95999718911373790483063913669503980620522012441942167225848717111735270447197185865254860957583127881797679096681485445342304937211983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (65627238709656876841530997687114914887822224389127008654258899507813953944812025847718109813920999158806919598659764101829906733066480127584179 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1508735005280160222571231743285239264315226465717237041148406792186843366991970058201575563907931496684356554573439544693633800365033217166107786977075347082189 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanH0) + (((-q11EdgeS003G032082F00AtanDown) * q11EdgeS003G032082F00AtanP6) / (13 : Rat))) = N3.frac (-1508735005280160222571231743285239264315226465717237041148406792186843366991970058201575563907931496684356554573439544693633800365033217166107786977075347082189) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-48406039729 : Int) * 1099511627776 - (-96812079459 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G032082F00AtanUp - q11EdgeS003G032082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1508735005280160222571231743285239264315226465717237041148406792186843366991970058201575563907931496684356554573439544693633800365033217166107786977075347082189 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1508735005264535871076900202167174370180111668356965307444368611576793286409045072648782636979229364638523777257784610903371160217441500047832949109117364751309 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanH0) + (((-q11EdgeS003G032082F00AtanDown) * q11EdgeS003G032082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G032082F00AtanUp - q11EdgeS003G032082F00AtanDown)) = N3.frac (-1508735005264535871076900202167174370180111668356965307444368611576793286409045072648782636979229364638523777257784610903371160217441500047832949109117364751309) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G032082F00AtanSeries.lo = N3.frac (-1508735005280210755545038179080407243183445544201700664261186419983507146344591074946113069167834239628913273742791826021724768383391626194292248166773586900019) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e212c2a8a56457b9
  have hBridge53 : q11EdgeS003G032082F00AtanSeries.hi = N3.frac (-1508735005264535871076900202167174370180111668356965307444368611576793286409045072648782636979229364638523777257784610903371160217441500047832949109117364751309) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38714fb6e02db848
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1508735005280210755545038179080407243183445544201700664261186419983507146344591074946113069167834239628913273742791826021724768383391626194292248166773586900019 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1508735005280210755545038179080407243183445544201700664261186419983507146344591074946113069167834239628913273742791826021724768383391626194292248166773586900019 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanH0) - (((-q11EdgeS003G032082F00AtanDown) * q11EdgeS003G032082F00AtanP6) / (13 : Rat))) = q11EdgeS003G032082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1508735005264535871076900202167174370180111668356965307444368611576793286409045072648782636979229364638523777257784610903371160217441500047832949109117364751309 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1508735005264535871076900202167174370180111668356965307444368611576793286409045072648782636979229364638523777257784610903371160217441500047832949109117364751309 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G032082F00AtanDown * q11EdgeS003G032082F00AtanH0) + (((-q11EdgeS003G032082F00AtanDown) * q11EdgeS003G032082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G032082F00AtanUp - q11EdgeS003G032082F00AtanDown)) = q11EdgeS003G032082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_017a51690f6a30ad : q11EdgeS003G032082F00AtanShifted.lo = N3.frac (257472200454843721811657394294440436032900005493483893888183356208875679763905330594414858889785303974337140245259098293979862154134213305489233436526570906739857373811302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93c0a03abb43e9ea : q11EdgeS003G032082F00AtanShifted.hi = N3.frac (257472200456338595287923901367097694507900223822354450707074054840537200102876019596504748017660645726509887617554267663297391470508466372595012570093885431485029207955611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanShifted_exact : atanS q11EdgeS003G032082F00AtanReduced = q11EdgeS003G032082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082F00AtanReduced q11EdgeS003G032082F00AtanRatio q11EdgeS003G032082F00AtanIndex q11EdgeS003G032082F00AtanSeries q11EdgeS003G032082F00AtanShifted
    q11EdgeS003G032082F00AtanIndex_exact q11EdgeS003G032082F00AtanRatio_exact q11EdgeS003G032082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G032082F00AtanSeries.lo = N3.frac (-1508735005280210755545038179080407243183445544201700664261186419983507146344591074946113069167834239628913273742791826021724768383391626194292248166773586900019) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e212c2a8a56457b9
  have hBridge9 : q11EdgeS003G032082F00AtanSeries.hi = N3.frac (-1508735005264535871076900202167174370180111668356965307444368611576793286409045072648782636979229364638523777257784610903371160217441500047832949109117364751309) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38714fb6e02db848
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1508735005280210755545038179080407243183445544201700664261186419983507146344591074946113069167834239628913273742791826021724768383391626194292248166773586900019 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (257472200454843721811657394294440436032900005493483893888183356208875679763905330594414858889785303974337140245259098293979862154134213305489233436526570906739857373811302461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G032082F00AtanSeries.lo) = N3.frac (257472200454843721811657394294440436032900005493483893888183356208875679763905330594414858889785303974337140245259098293979862154134213305489233436526570906739857373811302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1508735005264535871076900202167174370180111668356965307444368611576793286409045072648782636979229364638523777257784610903371160217441500047832949109117364751309 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (257472200456338595287923901367097694507900223822354450707074054840537200102876019596504748017660645726509887617554267663297391470508466372595012570093885431485029207955611587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G032082F00AtanSeries.hi) = N3.frac (257472200456338595287923901367097694507900223822354450707074054840537200102876019596504748017660645726509887617554267663297391470508466372595012570093885431485029207955611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G032082F00AtanShifted.lo = N3.frac (257472200454843721811657394294440436032900005493483893888183356208875679763905330594414858889785303974337140245259098293979862154134213305489233436526570906739857373811302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_017a51690f6a30ad
  have hBridge21 : q11EdgeS003G032082F00AtanShifted.hi = N3.frac (257472200456338595287923901367097694507900223822354450707074054840537200102876019596504748017660645726509887617554267663297391470508466372595012570093885431485029207955611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93c0a03abb43e9ea
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (257472200454843721811657394294440436032900005493483893888183356208875679763905330594414858889785303974337140245259098293979862154134213305489233436526570906739857373811302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (257472200454843721811657394294440436032900005493483893888183356208875679763905330594414858889785303974337140245259098293979862154134213305489233436526570906739857373811302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G032082F00AtanSeries.lo) = q11EdgeS003G032082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (257472200456338595287923901367097694507900223822354450707074054840537200102876019596504748017660645726509887617554267663297391470508466372595012570093885431485029207955611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (257472200456338595287923901367097694507900223822354450707074054840537200102876019596504748017660645726509887617554267663297391470508466372595012570093885431485029207955611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G032082F00AtanSeries.hi) = q11EdgeS003G032082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G032082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cb05ad87fc5267aa : q11EdgeS003G032082F00AtanPositive.lo = N3.frac (2316013686039272174709072612840168800706481199947859611280457314789753594806535275137784801726771282216454204159984965048950299136128433117083184316418886140013295206727278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90ac376d01aa64f7 : q11EdgeS003G032082F00AtanPositive.hi = N3.frac (2316013686040767048193530779909086154211189425493041234977770160141637884781187900788535265680149322042222334938325709571537922379531905261889529634492278860874421681164001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F00AtanPositive_exact : atanP q11EdgeS003G032082F00AtanMagnitude = q11EdgeS003G032082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082F00AtanMagnitude q11EdgeS003G032082F00AtanReduced q11EdgeS003G032082F00AtanShifted q11EdgeS003G032082F00AtanPositive
    q11EdgeS003G032082F00AtanReduced_exact q11EdgeS003G032082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F00AtanMagnitude = N3.frac (3650859867608119421181) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (1 : Int) * 578521766825000000000 < (3650859867608119421181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3072338100783119421180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082F00AtanShifted.lo = N3.frac (257472200454843721811657394294440436032900005493483893888183356208875679763905330594414858889785303974337140245259098293979862154134213305489233436526570906739857373811302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_017a51690f6a30ad
  have hBridge24 : q11EdgeS003G032082F00AtanShifted.hi = N3.frac (257472200456338595287923901367097694507900223822354450707074054840537200102876019596504748017660645726509887617554267663297391470508466372595012570093885431485029207955611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93c0a03abb43e9ea
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (257472200456338595287923901367097694507900223822354450707074054840537200102876019596504748017660645726509887617554267663297391470508466372595012570093885431485029207955611587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2316013686039272174709072612840168800706481199947859611280457314789753594806535275137784801726771282216454204159984965048950299136128433117083184316418886140013295206727278653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082F00AtanShifted.hi) = N3.frac (2316013686039272174709072612840168800706481199947859611280457314789753594806535275137784801726771282216454204159984965048950299136128433117083184316418886140013295206727278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (257472200454843721811657394294440436032900005493483893888183356208875679763905330594414858889785303974337140245259098293979862154134213305489233436526570906739857373811302461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2316013686040767048193530779909086154211189425493041234977770160141637884781187900788535265680149322042222334938325709571537922379531905261889529634492278860874421681164001219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082F00AtanShifted.lo) = N3.frac (2316013686040767048193530779909086154211189425493041234977770160141637884781187900788535265680149322042222334938325709571537922379531905261889529634492278860874421681164001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082F00AtanPositive.lo = N3.frac (2316013686039272174709072612840168800706481199947859611280457314789753594806535275137784801726771282216454204159984965048950299136128433117083184316418886140013295206727278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb05ad87fc5267aa
  have hBridge46 : q11EdgeS003G032082F00AtanPositive.hi = N3.frac (2316013686040767048193530779909086154211189425493041234977770160141637884781187900788535265680149322042222334938325709571537922379531905261889529634492278860874421681164001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90ac376d01aa64f7
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2316013686039272174709072612840168800706481199947859611280457314789753594806535275137784801726771282216454204159984965048950299136128433117083184316418886140013295206727278653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2316013686039272174709072612840168800706481199947859611280457314789753594806535275137784801726771282216454204159984965048950299136128433117083184316418886140013295206727278653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082F00AtanShifted.hi) = q11EdgeS003G032082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2316013686040767048193530779909086154211189425493041234977770160141637884781187900788535265680149322042222334938325709571537922379531905261889529634492278860874421681164001219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2316013686040767048193530779909086154211189425493041234977770160141637884781187900788535265680149322042222334938325709571537922379531905261889529634492278860874421681164001219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082F00AtanShifted.lo) = q11EdgeS003G032082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082F00AtanValue_exact : atanI q11EdgeS003G032082F00AtanArgument = q11EdgeS003G032082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082F00AtanArgument q11EdgeS003G032082F00AtanMagnitude q11EdgeS003G032082F00AtanPositive q11EdgeS003G032082F00AtanValue
    q11EdgeS003G032082F00AtanMagnitude_exact q11EdgeS003G032082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F00AtanArgument = N3.frac (3650859867608119421181) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (0 : Int) * 578521766825000000000 ≤ (3650859867608119421181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3650859867608119421181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082F00AtanPositive.lo = N3.frac (2316013686039272174709072612840168800706481199947859611280457314789753594806535275137784801726771282216454204159984965048950299136128433117083184316418886140013295206727278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb05ad87fc5267aa
  have hBridge10 : q11EdgeS003G032082F00AtanPositive.hi = N3.frac (2316013686040767048193530779909086154211189425493041234977770160141637884781187900788535265680149322042222334938325709571537922379531905261889529634492278860874421681164001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90ac376d01aa64f7
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1554314985638 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2316013686039272174709072612840168800706481199947859611280457314789753594806535275137784801726771282216454204159984965048950299136128433117083184316418886140013295206727278653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 856207114052603828448181688357588638976249436991862962390571864071037691378064871229374760973105001837365492155583896280022203225480759190752920083188715030328577462766665728 rfl
  have hInt13 : (2316013686039272174709072612840168800706481199947859611280457314789753594806535275137784801726771282216454204159984965048950299136128433117083184316418886140013295206727278653 : Int) * 1099511627776 < ((1554314985638 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 782124885199415177493419754904624736708179907052690964745815465661077273722474743489701920236010028816653293250259919260091033675734880032438007975293972969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G032082F00AtanPositive.lo) = N3.frac (1554314985638) 1099511627776 := root129_rdn_cert (1554314985638 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1554314985640 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2316013686040767048193530779909086154211189425493041234977770160141637884781187900788535265680149322042222334938325709571537922379531905261889529634492278860874421681164001219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 861505893016365133829258371071134812411012197942451145218635713171228935686539153876198822486462872821624561163813712685473278590563844935994494773632789379257458715938258943 rfl
  have hInt17 : (2316013686040767048193530779909086154211189425493041234977770160141637884781187900788535265680149322042222334938325709571537922379531905261889529634492278860874421681164001219 : Int) * 1099511627776 ≤ (1554314985640 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 776826106235653872112343072191078563273417146102102781917751616560886029414000460842877858722652157832394224242030102854639958310651794287196433284849898620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G032082F00AtanPositive.hi) = N3.frac (1554314985640) 1099511627776 := root129_rup_cert (1554314985640 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082F00AtanValue.lo = N3.frac (777157492819) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G032082F00AtanValue.hi = N3.frac (194289373205) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1554314985638 : Int) * 549755813888 = (777157492819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082F00AtanPositive.lo) = q11EdgeS003G032082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1554314985640 : Int) * 137438953472 = (194289373205 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082F00AtanPositive.hi) = q11EdgeS003G032082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082F00 : EV := ⟨⟨((103432474197 : Rat) / 137438953472), ((827459793581 : Rat) / 1099511627776)⟩, ⟨((574047024255 : Rat) / 549755813888), ((1148094048511 : Rat) / 1099511627776)⟩, ⟨((777157492819 : Rat) / 549755813888), ((194289373205 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G032082F00AtU_exact : edge q11EdgeS003G032082F00U q11EdgeS003G032082Y = q11EdgeS003G032082F00 := by
  refine q11Edge082_exact q11EdgeS003G032082F00U q11EdgeS003G032082Y q11EdgeS003G032082F00LogArgument q11EdgeS003G032082F00AtanArgument q11EdgeS003G032082F00LogValue q11EdgeS003G032082F00AtanValue q11EdgeS003G032082F00
    q11EdgeS003G032082F00LogArgument_exact q11EdgeS003G032082F00AtanArgument_exact q11EdgeS003G032082F00LogValue_exact q11EdgeS003G032082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F00U = N3.frac (3650859867608119421181) (1301057368805372845000) := rfl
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
  have hInt18 : (0 : Int) * 1301057368805372845000 ≤ (3650859867608119421181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3650859867608119421181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082F00LogValue.lo = N3.frac (574047024255) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G032082F00LogValue.hi = N3.frac (1148094048511) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (574047024255 : Int) * (549755813888 : Int) = (574047024255 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.lo) = N3.frac (574047024255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1148094048511 : Int) * (1099511627776 : Int) = (1148094048511 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.hi) = N3.frac (1148094048511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082F00AtanValue.lo = N3.frac (777157492819) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G032082F00AtanValue.hi = N3.frac (194289373205) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((574047024255 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (24291210367 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.lo) - (1 : Rat)) = N3.frac (24291210367) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3650859867608119421181 : Int) * (24291210367 : Int) * (715263852702577530670269071360000 : Int) = (88683805064506597977165946583427 : Int) * 1301057368805372845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.lo) - (1 : Rat))) = N3.frac (88683805064506597977165946583427) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (777157492819 : Int) * (2235199539695554783344590848 : Int) = (1405007893271672281030234375 : Int) * 260211473761074569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082F00AtanValue.lo) = N3.frac (1405007893271672281030234375) (2235199539695554783344590848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((88683805064506597977165946583427 : Int) * 2235199539695554783344590848 + (1405007893271672281030234375 : Int) * 715263852702577530670269071360000) * (715263852702577530670269071360000 : Int) = (538286330911441727906840946583427 : Int) * 715263852702577530670269071360000 * 2235199539695554783344590848 := rfl
  have hBridge57 : ((q11EdgeS003G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F00AtanValue.lo)) = N3.frac (538286330911441727906840946583427) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1148094048511 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (48582420735 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.hi) - (1 : Rat)) = N3.frac (48582420735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (286105541081031012268107628544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3650859867608119421181 : Int) * (48582420735 : Int) * (286105541081031012268107628544000 : Int) = (35473522026532811164388002517607 : Int) * 1301057368805372845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.hi) - (1 : Rat))) = N3.frac (35473522026532811164388002517607) (286105541081031012268107628544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (558799884923888695836147712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (194289373205 : Int) * (558799884923888695836147712 : Int) = (351251973318370040387890625 : Int) * 260211473761074569 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082F00AtanValue.hi) = N3.frac (351251973318370040387890625) (558799884923888695836147712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (286105541081031012268107628544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (558799884923888695836147712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (286105541081031012268107628544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35473522026532811164388002517607 : Int) * 558799884923888695836147712 + (351251973318370040387890625 : Int) * 286105541081031012268107628544000) * (286105541081031012268107628544000 : Int) = (215314532365538271842988002517607 : Int) * 286105541081031012268107628544000 * 558799884923888695836147712 := rfl
  have hBridge77 : ((q11EdgeS003G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F00AtanValue.hi)) = N3.frac (215314532365538271842988002517607) (286105541081031012268107628544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (715263852702577530670269071360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (827459793576 : Int) * 715263852702577530670269071360000 ≤ (538286330911441727906840946583427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360606702264119755949672971108352 rfl
  have hInt80 : (538286330911441727906840946583427 : Int) * 1099511627776 < ((827459793576 : Int)+1) * 715263852702577530670269071360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354657150438457774720596100251647 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F00AtanValue.lo))) = N3.frac (827459793576) 1099511627776 := root129_rdn_cert (827459793576 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (286105541081031012268107628544000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((827459793581 : Int)-1) * 286105541081031012268107628544000 < (215314532365538271842988002517607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57089655562940207531302722732031 rfl
  have hInt84 : (215314532365538271842988002517607 : Int) * 1099511627776 ≤ (827459793581 : Int) * 286105541081031012268107628544000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229015885518090804736804905811968 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F00AtanValue.hi))) = N3.frac (827459793581) 1099511627776 := root129_rup_cert (827459793581 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082F00.g.lo = N3.frac (103432474197) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (827459793576 : Int) * 137438953472 = (103432474197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F00AtanValue.lo))) = q11EdgeS003G032082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082F00.g.hi = N3.frac (827459793581) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (827459793581 : Int) * 1099511627776 = (827459793581 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F00AtanValue.hi))) = q11EdgeS003G032082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082F00.l.lo = N3.frac (574047024255) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (574047024255 : Int) * 549755813888 = (574047024255 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.lo) = q11EdgeS003G032082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082F00.l.hi = N3.frac (1148094048511) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1148094048511 : Int) * 1099511627776 = (1148094048511 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F00LogValue.hi) = q11EdgeS003G032082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082F00.a.lo = N3.frac (777157492819) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (777157492819 : Int) * 549755813888 = (777157492819 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G032082F00AtanValue.lo = q11EdgeS003G032082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082F00.a.hi = N3.frac (194289373205) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (194289373205 : Int) * 137438953472 = (194289373205 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G032082F00AtanValue.hi = q11EdgeS003G032082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082F00_exact : edge (q11EdgeS003G032082X + frequencyEdge 0) q11EdgeS003G032082Y = q11EdgeS003G032082F00 := by
  rw [q11EdgeS003G032082F00U_exact]
  exact q11EdgeS003G032082F00AtU_exact

end Li2Lean.P0.Q11Data
end
