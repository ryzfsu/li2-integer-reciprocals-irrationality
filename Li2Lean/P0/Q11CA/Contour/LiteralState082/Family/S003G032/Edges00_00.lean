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
def q11EdgeS003G032082P00U : Rat := ((2675066841004089787431 : Rat) / 1301057368805372845000)
def q11EdgeS003G032082P00LogArgument : Rat := ((7490670038529919861067455077303230765579761 : Rat) / 1692750276922759972597369339463394025000000)
def q11EdgeS003G032082P00AtanArgument : Rat := ((2675066841004089787431 : Rat) / 578521766825000000000)
theorem q11EdgeS003G032082P00U_exact : q11EdgeS003G032082X - pinnedEdge 0 = q11EdgeS003G032082P00U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 32 - (8 : Int) * 1301057368805372845000) * (1301057368805372845000 : Int) = (2675066841004089787431 : Int) * 1301057368805372845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G032082X - pinnedEdge 0) = N3.frac (2675066841004089787431) (1301057368805372845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082P00U = N3.frac (2675066841004089787431) (1301057368805372845000) := rfl
  have hInt9 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2675066841004089787431 : Int) * 1301057368805372845000 = (2675066841004089787431 : Int) * 1301057368805372845000 := rfl
  have hBridge12 : (q11EdgeS003G032082X - pinnedEdge 0) = q11EdgeS003G032082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082P00LogArgument_exact : q11EdgeS003G032082P00U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082P00LogArgument := by
  have hBridge1 : q11EdgeS003G032082P00U = N3.frac (2675066841004089787431) (1301057368805372845000) := rfl
  have hInt2 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2675066841004089787431 : Int) * (2675066841004089787431 : Int) * (1692750276922759972597369339463394025000000 : Int) = (7155982603839600190486830077303230765579761 : Int) * 1301057368805372845000 * 1301057368805372845000 := rfl
  have hBridge6 : (q11EdgeS003G032082P00U * q11EdgeS003G032082P00U) = N3.frac (7155982603839600190486830077303230765579761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00U ^ 2) = (q11EdgeS003G032082P00U * q11EdgeS003G032082P00U) := pow_two q11EdgeS003G032082P00U
  have hBridge8 : (q11EdgeS003G032082P00U ^ 2) = N3.frac (7155982603839600190486830077303230765579761) (1692750276922759972597369339463394025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7155982603839600190486830077303230765579761 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 1692750276922759972597369339463394025000000) * (1692750276922759972597369339463394025000000 : Int) = (7490670038529919861067455077303230765579761 : Int) * 1692750276922759972597369339463394025000000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082P00U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (7490670038529919861067455077303230765579761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082P00LogArgument = N3.frac (7490670038529919861067455077303230765579761) (1692750276922759972597369339463394025000000) := rfl
  have hInt23 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7490670038529919861067455077303230765579761 : Int) * 1692750276922759972597369339463394025000000 = (7490670038529919861067455077303230765579761 : Int) * 1692750276922759972597369339463394025000000 := rfl
  have hBridge26 : ((q11EdgeS003G032082P00U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082P00AtanArgument_exact : q11EdgeS003G032082P00U / q11EdgeS003G032082Y = q11EdgeS003G032082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G032082P00U = N3.frac (2675066841004089787431) (1301057368805372845000) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2675066841004089787431 : Int) * 260211473761074569 * (578521766825000000000 : Int) = (2675066841004089787431 : Int) * 1301057368805372845000 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082P00U / q11EdgeS003G032082Y) = N3.frac (2675066841004089787431) (578521766825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082P00AtanArgument = N3.frac (2675066841004089787431) (578521766825000000000) := rfl
  have hInt10 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2675066841004089787431 : Int) * 578521766825000000000 = (2675066841004089787431 : Int) * 578521766825000000000 := rfl
  have hBridge13 : (q11EdgeS003G032082P00U / q11EdgeS003G032082Y) = q11EdgeS003G032082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082P00LogK : Int := 2
def q11EdgeS003G032082P00LogDown : Rat := ((1216375344827 : Rat) / 1099511627776)
def q11EdgeS003G032082P00LogUp : Rat := ((304093836207 : Rat) / 274877906944)
def q11EdgeS003G032082P00LogY : Rat := ((116863717051 : Rat) / 2315886972603)
theorem q11EdgeS003G032082P00LogK_exact : logRed q11EdgeS003G032082P00LogArgument = q11EdgeS003G032082P00LogK := by
  have hBridge1 : q11EdgeS003G032082P00LogArgument = N3.frac (7490670038529919861067455077303230765579761) (1692750276922759972597369339463394025000000) := rfl
  have hInt2 : (1692750276922759972597369339463394025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-514038769107691725814854593907794537938159 : Int) * 7490670038529919861067455077303230765579761 + (2274697490168234339910236900311455992687168 : Int) * 1692750276922759972597369339463394025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082P00LogArgument.num = (7490670038529919861067455077303230765579761 : Int) ∧ q11EdgeS003G032082P00LogArgument.den = (1692750276922759972597369339463394025000000 : Nat) := N3.canonical hInt2 (-514038769107691725814854593907794537938159) (2274697490168234339910236900311455992687168) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7490670038529919861067455077303230765579761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7490670038529919861067455077303230765579761 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7490670038529919861067455077303230765579761 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1692750276922759972597369339463394025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1692750276922759972597369339463394025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1692750276922759972597369339463394025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6771001107691039890389477357853576100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7490670038529919861067455077303230765579761 : Int) * 1 * (6771001107691039890389477357853576100000000 : Int) = (7490670038529919861067455077303230765579761 : Int) * 1692750276922759972597369339463394025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082P00LogArgument / pow2z (2 : Int)) = N3.frac (7490670038529919861067455077303230765579761) (6771001107691039890389477357853576100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6771001107691039890389477357853576100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6771001107691039890389477357853576099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7490670038529919861067455077303230765579761 : Int) * 3 ≤ (4 : Int) * 6771001107691039890389477357853576100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4611994315174399978355544199504612103260717 rfl
  have hBridge42 : (q11EdgeS003G032082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6771001107691039890389477357853576100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6771001107691039890389477357853576099999999 rfl
  have hInt45 : (2 : Int) * 6771001107691039890389477357853576100000000 ≤ (7490670038529919861067455077303230765579761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8930007900207679802423410516202540096739283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G032082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G032082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7490670038529919861067455077303230765579761 : Int) - (Nat.log2 1692750276922759972597369339463394025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G032082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G032082P00LogDown_exact : rdn (q11EdgeS003G032082P00LogArgument / pow2z q11EdgeS003G032082P00LogK) = q11EdgeS003G032082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G032082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P00LogArgument = N3.frac (7490670038529919861067455077303230765579761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6771001107691039890389477357853576100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7490670038529919861067455077303230765579761 : Int) * 1 * (6771001107691039890389477357853576100000000 : Int) = (7490670038529919861067455077303230765579761 : Int) * 1692750276922759972597369339463394025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P00LogArgument / pow2z q11EdgeS003G032082P00LogK) = N3.frac (7490670038529919861067455077303230765579761) (6771001107691039890389477357853576100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6771001107691039890389477357853576100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1216375344827 : Int) * 6771001107691039890389477357853576100000000 ≤ (7490670038529919861067455077303230765579761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5257216070396496491978666193779854771041536 rfl
  have hInt18 : (7490670038529919861067455077303230765579761 : Int) * 1099511627776 < ((1216375344827 : Int)+1) * 6771001107691039890389477357853576100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1513785037294543398410811164073721328958463 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082P00LogArgument / pow2z q11EdgeS003G032082P00LogK)) = N3.frac (1216375344827) 1099511627776 := root129_rdn_cert (1216375344827 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P00LogDown = N3.frac (1216375344827) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1216375344827 : Int) * 1099511627776 = (1216375344827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082P00LogArgument / pow2z q11EdgeS003G032082P00LogK)) = q11EdgeS003G032082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P00LogUp_exact : rup (q11EdgeS003G032082P00LogArgument / pow2z q11EdgeS003G032082P00LogK) = q11EdgeS003G032082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G032082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P00LogArgument = N3.frac (7490670038529919861067455077303230765579761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6771001107691039890389477357853576100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7490670038529919861067455077303230765579761 : Int) * 1 * (6771001107691039890389477357853576100000000 : Int) = (7490670038529919861067455077303230765579761 : Int) * 1692750276922759972597369339463394025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P00LogArgument / pow2z q11EdgeS003G032082P00LogK) = N3.frac (7490670038529919861067455077303230765579761) (6771001107691039890389477357853576100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6771001107691039890389477357853576100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1216375344828 : Int)-1) * 6771001107691039890389477357853576100000000 < (7490670038529919861067455077303230765579761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5257216070396496491978666193779854771041535 rfl
  have hInt18 : (7490670038529919861067455077303230765579761 : Int) * 1099511627776 ≤ (1216375344828 : Int) * 6771001107691039890389477357853576100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1513785037294543398410811164073721328958464 rfl
  have hBridge19 : (rup (q11EdgeS003G032082P00LogArgument / pow2z q11EdgeS003G032082P00LogK)) = N3.frac (1216375344828) 1099511627776 := root129_rup_cert (1216375344828 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P00LogUp = N3.frac (304093836207) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1216375344828 : Int) * 274877906944 = (304093836207 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082P00LogArgument / pow2z q11EdgeS003G032082P00LogK)) = q11EdgeS003G032082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P00LogY_exact : logCoordinate q11EdgeS003G032082P00LogDown = q11EdgeS003G032082P00LogY := by
  have hBridge1 : q11EdgeS003G032082P00LogDown = N3.frac (1216375344827) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1216375344827 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (116863717051 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082P00LogDown - (1 : Rat)) = N3.frac (116863717051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1216375344827 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2315886972603 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082P00LogDown + (1 : Rat)) = N3.frac (2315886972603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116863717051 : Int) * 1099511627776 * (2315886972603 : Int) = (116863717051 : Int) * 1099511627776 * (2315886972603 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082P00LogDown - (1 : Rat)) / (q11EdgeS003G032082P00LogDown + (1 : Rat))) = N3.frac (116863717051) (2315886972603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082P00LogDown = ((q11EdgeS003G032082P00LogDown - (1 : Rat)) / (q11EdgeS003G032082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082P00LogDown = N3.frac (116863717051) (2315886972603) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt23 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116863717051 : Int) * 2315886972603 = (116863717051 : Int) * 2315886972603 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082P00LogDown = q11EdgeS003G032082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082P00LogH0 : Rat := ((570009517232930338052524715839263942742004634128369569083062974369511403693278393398292933848012640101303629047643706689456356 : Rat) / 569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955)
def q11EdgeS003G032082P00LogH1 : Rat := ((35450415394938787789096856320920962057471067192261600275176742117149331232809375335711353521488751801 : Rat) / 106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995)
def q11EdgeS003G032082P00LogH2 : Rat := ((3967020020614910295078144457348119390615200743848800005626969760426128309536 : Rat) / 19799017211108082448330611614426450451856680449172242417287400180060496279555)
def q11EdgeS003G032082P00LogH3 : Rat := ((105682222521355207170853778415157872101399941775725 : Rat) / 738310269681250474838727022373664177843770249409279)
def q11EdgeS003G032082P00LogH4 : Rat := ((2189613752735628107103004 : Rat) / 19665552389531724399517233)
def q11EdgeS003G032082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P00LogP1 : Rat := ((13657128362976188136601 : Rat) / 5363332469872288472595609)
def q11EdgeS003G032082P00LogP2 : Rat := ((186517155122808656418995838033164532635833201 : Rat) / 28765335182386382136573780092480422513393646080881)
def q11EdgeS003G032082P00LogP3 : Rat := ((2547288729409339528782435658785821619902481516831363825405239089801 : Rat) / 154278056190452590506472298294232081443039068435108382472369352052419451529)
def q11EdgeS003G032082P00LogP4 : Rat := ((34788649155105867424369149425012256200731271058989781998334159987388121486737723493906401 : Rat) / 827444508155035796457913462021379941993277177623587187085900219836014147290077859784898970793736161)
def q11EdgeS003G032082P00LogP5 : Rat := ((475113047085823945707552550316027543631771452082217794106271968355656913982640394359043151302374430770496283001 : Rat) / 4437859997605409079176183572906754476865240986599121890162611426209877708122489762068731513268823610007376143145322393117049)
def q11EdgeS003G032082P00LogP6 : Rat := ((6488679870975847377170897743409452945891946604016470789658691490991654856049741666345728901064741202042566101269174417552742942219601 : Rat) / 23801718621904446883277392427998505279023837303716023857721335380920847262868872176301779970005891368369858777924688182643820860646077314601180437841)
theorem q11EdgeS003G032082P00LogH6_exact : hsum (q11EdgeS003G032082P00LogY ^ 2) 6 0 = q11EdgeS003G032082P00LogH6 := by
  have hBridge1 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt2 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge6 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge8 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082P00LogH5_exact : hsum (q11EdgeS003G032082P00LogY ^ 2) 5 1 = q11EdgeS003G032082P00LogH5 := by
  have hBridge1 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt2 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge6 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge8 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13657128362976188136601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5363332469872288472595609 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH6)) = q11EdgeS003G032082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P00LogY ^ 2) 5 0 q11EdgeS003G032082P00LogH6 q11EdgeS003G032082P00LogH5 q11EdgeS003G032082P00LogH6_exact hBridge32
theorem q11EdgeS003G032082P00LogH4_exact : hsum (q11EdgeS003G032082P00LogY ^ 2) 4 2 = q11EdgeS003G032082P00LogH4 := by
  have hBridge1 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt2 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge6 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge8 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P00LogH4 = N3.frac (2189613752735628107103004) (19665552389531724399517233) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58996657168595173198551699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13657128362976188136601 : Int) * (1 : Int) * (58996657168595173198551699 : Int) = (13657128362976188136601 : Int) * 5363332469872288472595609 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH5) = N3.frac (13657128362976188136601) (58996657168595173198551699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58996657168595173198551699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19665552389531724399517233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58996657168595173198551699 + (13657128362976188136601 : Int) * 9) * (19665552389531724399517233 : Int) = (2189613752735628107103004 : Int) * 9 * 58996657168595173198551699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH5)) = N3.frac (2189613752735628107103004) (19665552389531724399517233) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19665552389531724399517233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19665552389531724399517233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2189613752735628107103004 : Int) * 19665552389531724399517233 = (2189613752735628107103004 : Int) * 19665552389531724399517233 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH5)) = q11EdgeS003G032082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P00LogY ^ 2) 4 1 q11EdgeS003G032082P00LogH5 q11EdgeS003G032082P00LogH4 q11EdgeS003G032082P00LogH5_exact hBridge32
theorem q11EdgeS003G032082P00LogH3_exact : hsum (q11EdgeS003G032082P00LogY ^ 2) 3 3 = q11EdgeS003G032082P00LogH3 := by
  have hBridge1 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt2 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge6 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge8 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P00LogH3 = N3.frac (105682222521355207170853778415157872101399941775725) (738310269681250474838727022373664177843770249409279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P00LogH4 = N3.frac (2189613752735628107103004) (19665552389531724399517233) := rfl
  have hInt19 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19665552389531724399517233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105472895668750067834103860339094882549110035629897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13657128362976188136601 : Int) * (2189613752735628107103004 : Int) * (105472895668750067834103860339094882549110035629897 : Int) = (29903836086448476678559725151855650327129449404 : Int) * 5363332469872288472595609 * 19665552389531724399517233 := rfl
  have hBridge23 : ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH4) = N3.frac (29903836086448476678559725151855650327129449404) (105472895668750067834103860339094882549110035629897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105472895668750067834103860339094882549110035629897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (738310269681250474838727022373664177843770249409279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 105472895668750067834103860339094882549110035629897 + (29903836086448476678559725151855650327129449404 : Int) * 7) * (738310269681250474838727022373664177843770249409279 : Int) = (105682222521355207170853778415157872101399941775725 : Int) * 7 * 105472895668750067834103860339094882549110035629897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH4)) = N3.frac (105682222521355207170853778415157872101399941775725) (738310269681250474838727022373664177843770249409279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (738310269681250474838727022373664177843770249409279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (738310269681250474838727022373664177843770249409279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105682222521355207170853778415157872101399941775725 : Int) * 738310269681250474838727022373664177843770249409279 = (105682222521355207170853778415157872101399941775725 : Int) * 738310269681250474838727022373664177843770249409279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH4)) = q11EdgeS003G032082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P00LogY ^ 2) 3 2 q11EdgeS003G032082P00LogH4 q11EdgeS003G032082P00LogH3 q11EdgeS003G032082P00LogH4_exact hBridge32
theorem q11EdgeS003G032082P00LogH2_exact : hsum (q11EdgeS003G032082P00LogY ^ 2) 2 4 = q11EdgeS003G032082P00LogH2 := by
  have hBridge1 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt2 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge6 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge8 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P00LogH2 = N3.frac (3967020020614910295078144457348119390615200743848800005626969760426128309536) (19799017211108082448330611614426450451856680449172242417287400180060496279555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P00LogH3 = N3.frac (105682222521355207170853778415157872101399941775725) (738310269681250474838727022373664177843770249409279) := rfl
  have hInt19 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (738310269681250474838727022373664177843770249409279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3959803442221616489666122322885290090371336089834448483457480036012099255911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13657128362976188136601 : Int) * (105682222521355207170853778415157872101399941775725 : Int) * (3959803442221616489666122322885290090371336089834448483457480036012099255911 : Int) = (1443315678658761082404426892565860048772930802870304433897944882805810725 : Int) * 5363332469872288472595609 * 738310269681250474838727022373664177843770249409279 := rfl
  have hBridge23 : ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH3) = N3.frac (1443315678658761082404426892565860048772930802870304433897944882805810725) (3959803442221616489666122322885290090371336089834448483457480036012099255911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3959803442221616489666122322885290090371336089834448483457480036012099255911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19799017211108082448330611614426450451856680449172242417287400180060496279555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3959803442221616489666122322885290090371336089834448483457480036012099255911 + (1443315678658761082404426892565860048772930802870304433897944882805810725 : Int) * 5) * (19799017211108082448330611614426450451856680449172242417287400180060496279555 : Int) = (3967020020614910295078144457348119390615200743848800005626969760426128309536 : Int) * 5 * 3959803442221616489666122322885290090371336089834448483457480036012099255911 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH3)) = N3.frac (3967020020614910295078144457348119390615200743848800005626969760426128309536) (19799017211108082448330611614426450451856680449172242417287400180060496279555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19799017211108082448330611614426450451856680449172242417287400180060496279555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19799017211108082448330611614426450451856680449172242417287400180060496279555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3967020020614910295078144457348119390615200743848800005626969760426128309536 : Int) * 19799017211108082448330611614426450451856680449172242417287400180060496279555 = (3967020020614910295078144457348119390615200743848800005626969760426128309536 : Int) * 19799017211108082448330611614426450451856680449172242417287400180060496279555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH3)) = q11EdgeS003G032082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P00LogY ^ 2) 2 3 q11EdgeS003G032082P00LogH3 q11EdgeS003G032082P00LogH2 q11EdgeS003G032082P00LogH3_exact hBridge32
theorem q11EdgeS003G032082P00LogH1_exact : hsum (q11EdgeS003G032082P00LogY ^ 2) 1 5 = q11EdgeS003G032082P00LogH1 := by
  have hBridge1 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt2 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge6 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge8 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P00LogH1 = N3.frac (35450415394938787789096856320920962057471067192261600275176742117149331232809375335711353521488751801) (106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P00LogH2 = N3.frac (3967020020614910295078144457348119390615200743848800005626969760426128309536) (19799017211108082448330611614426450451856680449172242417287400180060496279555) := rfl
  have hInt19 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19799017211108082448330611614426450451856680449172242417287400180060496279555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13657128362976188136601 : Int) * (3967020020614910295078144457348119390615200743848800005626969760426128309536 : Int) * (106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995 : Int) = (54178101640034273952780445561931205536432371697037272057677157497614932067155778246230881978927136 : Int) * 5363332469872288472595609 * 19799017211108082448330611614426450451856680449172242417287400180060496279555 := rfl
  have hBridge23 : ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH2) = N3.frac (54178101640034273952780445561931205536432371697037272057677157497614932067155778246230881978927136) (106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995 + (54178101640034273952780445561931205536432371697037272057677157497614932067155778246230881978927136 : Int) * 3) * (106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995 : Int) = (35450415394938787789096856320920962057471067192261600275176742117149331232809375335711353521488751801 : Int) * 3 * 106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH2)) = N3.frac (35450415394938787789096856320920962057471067192261600275176742117149331232809375335711353521488751801) (106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35450415394938787789096856320920962057471067192261600275176742117149331232809375335711353521488751801 : Int) * 106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995 = (35450415394938787789096856320920962057471067192261600275176742117149331232809375335711353521488751801 : Int) * 106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH2)) = q11EdgeS003G032082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P00LogY ^ 2) 1 4 q11EdgeS003G032082P00LogH2 q11EdgeS003G032082P00LogH1 q11EdgeS003G032082P00LogH2_exact hBridge32
theorem q11EdgeS003G032082P00LogH0_exact : hsum (q11EdgeS003G032082P00LogY ^ 2) 0 6 = q11EdgeS003G032082P00LogH0 := by
  have hBridge1 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt2 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge6 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge8 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P00LogH0 = N3.frac (570009517232930338052524715839263942742004634128369569083062974369511403693278393398292933848012640101303629047643706689456356) (569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P00LogH1 = N3.frac (35450415394938787789096856320920962057471067192261600275176742117149331232809375335711353521488751801) (106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995) := rfl
  have hInt19 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13657128362976188136601 : Int) * (35450415394938787789096856320920962057471067192261600275176742117149331232809375335711353521488751801 : Int) * (569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955 : Int) = (484150873569506224914490649563784877632040848148926512194508005910431150892207266139056311846943483690357343993999572768401 : Int) * 5363332469872288472595609 * 106188711879896260545432227626077092555803904461693689009357194878955148902226658672395367918529473995 := rfl
  have hBridge23 : ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH1) = N3.frac (484150873569506224914490649563784877632040848148926512194508005910431150892207266139056311846943483690357343993999572768401) (569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955 + (484150873569506224914490649563784877632040848148926512194508005910431150892207266139056311846943483690357343993999572768401 : Int) * 1) * (569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955 : Int) = (570009517232930338052524715839263942742004634128369569083062974369511403693278393398292933848012640101303629047643706689456356 : Int) * 1 * 569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH1)) = N3.frac (570009517232930338052524715839263942742004634128369569083062974369511403693278393398292933848012640101303629047643706689456356) (569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (570009517232930338052524715839263942742004634128369569083062974369511403693278393398292933848012640101303629047643706689456356 : Int) * 569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955 = (570009517232930338052524715839263942742004634128369569083062974369511403693278393398292933848012640101303629047643706689456356 : Int) * 569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P00LogY ^ 2) * q11EdgeS003G032082P00LogH1)) = q11EdgeS003G032082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P00LogY ^ 2) 0 5 q11EdgeS003G032082P00LogH1 q11EdgeS003G032082P00LogH0 q11EdgeS003G032082P00LogH1_exact hBridge32
theorem q11EdgeS003G032082P00LogP0_exact : (q11EdgeS003G032082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P00LogP0 := by
  have hBridge1 : q11EdgeS003G032082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082P00LogP1_exact : (q11EdgeS003G032082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P00LogP1 := by
  have hBridge1 : q11EdgeS003G032082P00LogP1 = N3.frac (13657128362976188136601) (5363332469872288472595609) := rfl
  have hBridge2 : q11EdgeS003G032082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt4 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge8 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge10 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13657128362976188136601 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 1 * 5363332469872288472595609 := rfl
  have hBridge15 : (q11EdgeS003G032082P00LogP0 * (q11EdgeS003G032082P00LogY ^ 2)) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13657128362976188136601 : Int) * 5363332469872288472595609 = (13657128362976188136601 : Int) * 5363332469872288472595609 := rfl
  have hBridge19 : (q11EdgeS003G032082P00LogP0 * (q11EdgeS003G032082P00LogY ^ 2)) = q11EdgeS003G032082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P00LogY ^ 2) 0 q11EdgeS003G032082P00LogP0 q11EdgeS003G032082P00LogP1 q11EdgeS003G032082P00LogP0_exact hBridge19
theorem q11EdgeS003G032082P00LogP2_exact : (q11EdgeS003G032082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P00LogP2 := by
  have hBridge1 : q11EdgeS003G032082P00LogP2 = N3.frac (186517155122808656418995838033164532635833201) (28765335182386382136573780092480422513393646080881) := rfl
  have hBridge2 : q11EdgeS003G032082P00LogP1 = N3.frac (13657128362976188136601) (5363332469872288472595609) := rfl
  have hBridge3 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt4 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge8 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge10 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge9.trans hBridge8
  have hInt11 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28765335182386382136573780092480422513393646080881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13657128362976188136601 : Int) * (13657128362976188136601 : Int) * (28765335182386382136573780092480422513393646080881 : Int) = (186517155122808656418995838033164532635833201 : Int) * 5363332469872288472595609 * 5363332469872288472595609 := rfl
  have hBridge15 : (q11EdgeS003G032082P00LogP1 * (q11EdgeS003G032082P00LogY ^ 2)) = N3.frac (186517155122808656418995838033164532635833201) (28765335182386382136573780092480422513393646080881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28765335182386382136573780092480422513393646080881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28765335182386382136573780092480422513393646080881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (186517155122808656418995838033164532635833201 : Int) * 28765335182386382136573780092480422513393646080881 = (186517155122808656418995838033164532635833201 : Int) * 28765335182386382136573780092480422513393646080881 := rfl
  have hBridge19 : (q11EdgeS003G032082P00LogP1 * (q11EdgeS003G032082P00LogY ^ 2)) = q11EdgeS003G032082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P00LogY ^ 2) 1 q11EdgeS003G032082P00LogP1 q11EdgeS003G032082P00LogP2 q11EdgeS003G032082P00LogP1_exact hBridge19
theorem q11EdgeS003G032082P00LogP3_exact : (q11EdgeS003G032082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P00LogP3 := by
  have hBridge1 : q11EdgeS003G032082P00LogP3 = N3.frac (2547288729409339528782435658785821619902481516831363825405239089801) (154278056190452590506472298294232081443039068435108382472369352052419451529) := rfl
  have hBridge2 : q11EdgeS003G032082P00LogP2 = N3.frac (186517155122808656418995838033164532635833201) (28765335182386382136573780092480422513393646080881) := rfl
  have hBridge3 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt4 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge8 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge10 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge9.trans hBridge8
  have hInt11 : (28765335182386382136573780092480422513393646080881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (154278056190452590506472298294232081443039068435108382472369352052419451529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186517155122808656418995838033164532635833201 : Int) * (13657128362976188136601 : Int) * (154278056190452590506472298294232081443039068435108382472369352052419451529 : Int) = (2547288729409339528782435658785821619902481516831363825405239089801 : Int) * 28765335182386382136573780092480422513393646080881 * 5363332469872288472595609 := rfl
  have hBridge15 : (q11EdgeS003G032082P00LogP2 * (q11EdgeS003G032082P00LogY ^ 2)) = N3.frac (2547288729409339528782435658785821619902481516831363825405239089801) (154278056190452590506472298294232081443039068435108382472369352052419451529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (154278056190452590506472298294232081443039068435108382472369352052419451529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (154278056190452590506472298294232081443039068435108382472369352052419451529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2547288729409339528782435658785821619902481516831363825405239089801 : Int) * 154278056190452590506472298294232081443039068435108382472369352052419451529 = (2547288729409339528782435658785821619902481516831363825405239089801 : Int) * 154278056190452590506472298294232081443039068435108382472369352052419451529 := rfl
  have hBridge19 : (q11EdgeS003G032082P00LogP2 * (q11EdgeS003G032082P00LogY ^ 2)) = q11EdgeS003G032082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P00LogY ^ 2) 2 q11EdgeS003G032082P00LogP2 q11EdgeS003G032082P00LogP3 q11EdgeS003G032082P00LogP2_exact hBridge19
theorem q11EdgeS003G032082P00LogP4_exact : (q11EdgeS003G032082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P00LogP4 := by
  have hBridge1 : q11EdgeS003G032082P00LogP4 = N3.frac (34788649155105867424369149425012256200731271058989781998334159987388121486737723493906401) (827444508155035796457913462021379941993277177623587187085900219836014147290077859784898970793736161) := rfl
  have hBridge2 : q11EdgeS003G032082P00LogP3 = N3.frac (2547288729409339528782435658785821619902481516831363825405239089801) (154278056190452590506472298294232081443039068435108382472369352052419451529) := rfl
  have hBridge3 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt4 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge8 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge10 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge9.trans hBridge8
  have hInt11 : (154278056190452590506472298294232081443039068435108382472369352052419451529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (827444508155035796457913462021379941993277177623587187085900219836014147290077859784898970793736161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2547288729409339528782435658785821619902481516831363825405239089801 : Int) * (13657128362976188136601 : Int) * (827444508155035796457913462021379941993277177623587187085900219836014147290077859784898970793736161 : Int) = (34788649155105867424369149425012256200731271058989781998334159987388121486737723493906401 : Int) * 154278056190452590506472298294232081443039068435108382472369352052419451529 * 5363332469872288472595609 := rfl
  have hBridge15 : (q11EdgeS003G032082P00LogP3 * (q11EdgeS003G032082P00LogY ^ 2)) = N3.frac (34788649155105867424369149425012256200731271058989781998334159987388121486737723493906401) (827444508155035796457913462021379941993277177623587187085900219836014147290077859784898970793736161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (827444508155035796457913462021379941993277177623587187085900219836014147290077859784898970793736161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (827444508155035796457913462021379941993277177623587187085900219836014147290077859784898970793736161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34788649155105867424369149425012256200731271058989781998334159987388121486737723493906401 : Int) * 827444508155035796457913462021379941993277177623587187085900219836014147290077859784898970793736161 = (34788649155105867424369149425012256200731271058989781998334159987388121486737723493906401 : Int) * 827444508155035796457913462021379941993277177623587187085900219836014147290077859784898970793736161 := rfl
  have hBridge19 : (q11EdgeS003G032082P00LogP3 * (q11EdgeS003G032082P00LogY ^ 2)) = q11EdgeS003G032082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P00LogY ^ 2) 3 q11EdgeS003G032082P00LogP3 q11EdgeS003G032082P00LogP4 q11EdgeS003G032082P00LogP3_exact hBridge19
theorem q11EdgeS003G032082P00LogP5_exact : (q11EdgeS003G032082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P00LogP5 := by
  have hBridge1 : q11EdgeS003G032082P00LogP5 = N3.frac (475113047085823945707552550316027543631771452082217794106271968355656913982640394359043151302374430770496283001) (4437859997605409079176183572906754476865240986599121890162611426209877708122489762068731513268823610007376143145322393117049) := rfl
  have hBridge2 : q11EdgeS003G032082P00LogP4 = N3.frac (34788649155105867424369149425012256200731271058989781998334159987388121486737723493906401) (827444508155035796457913462021379941993277177623587187085900219836014147290077859784898970793736161) := rfl
  have hBridge3 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt4 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge8 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge10 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge9.trans hBridge8
  have hInt11 : (827444508155035796457913462021379941993277177623587187085900219836014147290077859784898970793736161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4437859997605409079176183572906754476865240986599121890162611426209877708122489762068731513268823610007376143145322393117049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34788649155105867424369149425012256200731271058989781998334159987388121486737723493906401 : Int) * (13657128362976188136601 : Int) * (4437859997605409079176183572906754476865240986599121890162611426209877708122489762068731513268823610007376143145322393117049 : Int) = (475113047085823945707552550316027543631771452082217794106271968355656913982640394359043151302374430770496283001 : Int) * 827444508155035796457913462021379941993277177623587187085900219836014147290077859784898970793736161 * 5363332469872288472595609 := rfl
  have hBridge15 : (q11EdgeS003G032082P00LogP4 * (q11EdgeS003G032082P00LogY ^ 2)) = N3.frac (475113047085823945707552550316027543631771452082217794106271968355656913982640394359043151302374430770496283001) (4437859997605409079176183572906754476865240986599121890162611426209877708122489762068731513268823610007376143145322393117049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4437859997605409079176183572906754476865240986599121890162611426209877708122489762068731513268823610007376143145322393117049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4437859997605409079176183572906754476865240986599121890162611426209877708122489762068731513268823610007376143145322393117049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (475113047085823945707552550316027543631771452082217794106271968355656913982640394359043151302374430770496283001 : Int) * 4437859997605409079176183572906754476865240986599121890162611426209877708122489762068731513268823610007376143145322393117049 = (475113047085823945707552550316027543631771452082217794106271968355656913982640394359043151302374430770496283001 : Int) * 4437859997605409079176183572906754476865240986599121890162611426209877708122489762068731513268823610007376143145322393117049 := rfl
  have hBridge19 : (q11EdgeS003G032082P00LogP4 * (q11EdgeS003G032082P00LogY ^ 2)) = q11EdgeS003G032082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P00LogY ^ 2) 4 q11EdgeS003G032082P00LogP4 q11EdgeS003G032082P00LogP5 q11EdgeS003G032082P00LogP4_exact hBridge19
theorem q11EdgeS003G032082P00LogP6_exact : (q11EdgeS003G032082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P00LogP6 := by
  have hBridge1 : q11EdgeS003G032082P00LogP6 = N3.frac (6488679870975847377170897743409452945891946604016470789658691490991654856049741666345728901064741202042566101269174417552742942219601) (23801718621904446883277392427998505279023837303716023857721335380920847262868872176301779970005891368369858777924688182643820860646077314601180437841) := rfl
  have hBridge2 : q11EdgeS003G032082P00LogP5 = N3.frac (475113047085823945707552550316027543631771452082217794106271968355656913982640394359043151302374430770496283001) (4437859997605409079176183572906754476865240986599121890162611426209877708122489762068731513268823610007376143145322393117049) := rfl
  have hBridge3 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hInt4 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge8 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge10 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge9.trans hBridge8
  have hInt11 : (4437859997605409079176183572906754476865240986599121890162611426209877708122489762068731513268823610007376143145322393117049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23801718621904446883277392427998505279023837303716023857721335380920847262868872176301779970005891368369858777924688182643820860646077314601180437841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (475113047085823945707552550316027543631771452082217794106271968355656913982640394359043151302374430770496283001 : Int) * (13657128362976188136601 : Int) * (23801718621904446883277392427998505279023837303716023857721335380920847262868872176301779970005891368369858777924688182643820860646077314601180437841 : Int) = (6488679870975847377170897743409452945891946604016470789658691490991654856049741666345728901064741202042566101269174417552742942219601 : Int) * 4437859997605409079176183572906754476865240986599121890162611426209877708122489762068731513268823610007376143145322393117049 * 5363332469872288472595609 := rfl
  have hBridge15 : (q11EdgeS003G032082P00LogP5 * (q11EdgeS003G032082P00LogY ^ 2)) = N3.frac (6488679870975847377170897743409452945891946604016470789658691490991654856049741666345728901064741202042566101269174417552742942219601) (23801718621904446883277392427998505279023837303716023857721335380920847262868872176301779970005891368369858777924688182643820860646077314601180437841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23801718621904446883277392427998505279023837303716023857721335380920847262868872176301779970005891368369858777924688182643820860646077314601180437841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23801718621904446883277392427998505279023837303716023857721335380920847262868872176301779970005891368369858777924688182643820860646077314601180437841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6488679870975847377170897743409452945891946604016470789658691490991654856049741666345728901064741202042566101269174417552742942219601 : Int) * 23801718621904446883277392427998505279023837303716023857721335380920847262868872176301779970005891368369858777924688182643820860646077314601180437841 = (6488679870975847377170897743409452945891946604016470789658691490991654856049741666345728901064741202042566101269174417552742942219601 : Int) * 23801718621904446883277392427998505279023837303716023857721335380920847262868872176301779970005891368369858777924688182643820860646077314601180437841 := rfl
  have hBridge19 : (q11EdgeS003G032082P00LogP5 * (q11EdgeS003G032082P00LogY ^ 2)) = q11EdgeS003G032082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P00LogY ^ 2) 5 q11EdgeS003G032082P00LogP5 q11EdgeS003G032082P00LogP6 q11EdgeS003G032082P00LogP5_exact hBridge19
def q11EdgeS003G032082P00LogPositive : QI := ⟨((817653835365 : Rat) / 549755813888), ((408826917683 : Rat) / 274877906944)⟩
theorem q11EdgeS003G032082P00LogPositive_exact : logPos q11EdgeS003G032082P00LogArgument q11EdgeS003G032082P00LogK = q11EdgeS003G032082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082P00LogArgument q11EdgeS003G032082P00LogK q11EdgeS003G032082P00LogDown q11EdgeS003G032082P00LogUp q11EdgeS003G032082P00LogY q11EdgeS003G032082P00LogH0 q11EdgeS003G032082P00LogP6 q11EdgeS003G032082P00LogPositive
    q11EdgeS003G032082P00LogDown_exact q11EdgeS003G032082P00LogUp_exact q11EdgeS003G032082P00LogY_exact q11EdgeS003G032082P00LogH0_exact q11EdgeS003G032082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P00LogDown = N3.frac (1216375344827) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082P00LogUp = N3.frac (304093836207) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G032082P00LogY = N3.frac (116863717051) (2315886972603) := rfl
  have hBridge7 : q11EdgeS003G032082P00LogH0 = N3.frac (570009517232930338052524715839263942742004634128369569083062974369511403693278393398292933848012640101303629047643706689456356) (569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955) := rfl
  have hBridge8 : q11EdgeS003G032082P00LogP6 = N3.frac (6488679870975847377170897743409452945891946604016470789658691490991654856049741666345728901064741202042566101269174417552742942219601) (23801718621904446883277392427998505279023837303716023857721335380920847262868872176301779970005891368369858777924688182643820860646077314601180437841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1216375344827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216375344826 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2315886972603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2315886972602 rfl
  have hInt15 : (0 : Int) * 2315886972603 ≤ (116863717051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116863717051 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G032082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116863717051 : Int) * (570009517232930338052524715839263942742004634128369569083062974369511403693278393398292933848012640101303629047643706689456356 : Int) * (1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865 : Int) = (66613430938286279485764026768023919400708294655308559333281868953133045802329122556669971767626809811470243281263298736817463512597526156 : Int) * 2315886972603 * 569525366359360831827610225189700157864372593280220642570868466363600972542386186132153877536165696617613271703649707116687955 := rfl
  have hBridge21 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogH0) = N3.frac (66613430938286279485764026768023919400708294655308559333281868953133045802329122556669971767626809811470243281263298736817463512597526156) (1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (66613430938286279485764026768023919400708294655308559333281868953133045802329122556669971767626809811470243281263298736817463512597526156 : Int) * (1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865 : Int) = (133226861876572558971528053536047838801416589310617118666563737906266091604658245113339943535253619622940486562526597473634927025195052312 : Int) * 1 * 1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogH0)) = N3.frac (133226861876572558971528053536047838801416589310617118666563737906266091604658245113339943535253619622940486562526597473634927025195052312) (1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (23801718621904446883277392427998505279023837303716023857721335380920847262868872176301779970005891368369858777924688182643820860646077314601180437841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (55122090082030738694856499256749454045247628372374920733878784601323212773975151316940509295257167905168561316402651402435768221606301934759203772521739511470123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116863717051 : Int) * (6488679870975847377170897743409452945891946604016470789658691490991654856049741666345728901064741202042566101269174417552742942219601 : Int) * (55122090082030738694856499256749454045247628372374920733878784601323212773975151316940509295257167905168561316402651402435768221606301934759203772521739511470123 : Int) = (758291248476240615140660270757456709107414860751381182506279859266150068499647145677472511436383088468044068116685011121251479068488693170116651 : Int) * 2315886972603 * 23801718621904446883277392427998505279023837303716023857721335380920847262868872176301779970005891368369858777924688182643820860646077314601180437841 := rfl
  have hBridge31 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogP6) = N3.frac (758291248476240615140660270757456709107414860751381182506279859266150068499647145677472511436383088468044068116685011121251479068488693170116651) (55122090082030738694856499256749454045247628372374920733878784601323212773975151316940509295257167905168561316402651402435768221606301934759203772521739511470123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2315886972603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (116863717051 : Int) * (116863717051 : Int) * (5363332469872288472595609 : Int) = (13657128362976188136601 : Int) * 2315886972603 * 2315886972603 := rfl
  have hBridge36 : (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) = N3.frac (13657128362976188136601) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G032082P00LogY ^ 2) = (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogY) := pow_two q11EdgeS003G032082P00LogY
  have hBridge38 : (q11EdgeS003G032082P00LogY ^ 2) = N3.frac (13657128362976188136601) (5363332469872288472595609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5363332469872288472595609 - (13657128362976188136601 : Int) * 1) * (5363332469872288472595609 : Int) = (5349675341509312284459008 : Int) * 1 * 5363332469872288472595609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G032082P00LogY ^ 2)) = N3.frac (5349675341509312284459008) (5363332469872288472595609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (55122090082030738694856499256749454045247628372374920733878784601323212773975151316940509295257167905168561316402651402435768221606301934759203772521739511470123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5363332469872288472595609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (54981727823283099222705212504919383014540906805944845339778940605610447869079170149665018807641297896110949618189742647850743936821760996874499726249077952741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5349675341509312284459008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (758291248476240615140660270757456709107414860751381182506279859266150068499647145677472511436383088468044068116685011121251479068488693170116651 : Int) * 5363332469872288472595609 * (54981727823283099222705212504919383014540906805944845339778940605610447869079170149665018807641297896110949618189742647850743936821760996874499726249077952741376 : Int) = (758291248476240615140660270757456709107414860751381182506279859266150068499647145677472511436383088468044068116685011121251479068488693170116651 : Int) * 55122090082030738694856499256749454045247628372374920733878784601323212773975151316940509295257167905168561316402651402435768221606301934759203772521739511470123 * (5349675341509312284459008 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogP6) / ((1 : Rat) - (q11EdgeS003G032082P00LogY ^ 2))) = N3.frac (758291248476240615140660270757456709107414860751381182506279859266150068499647145677472511436383088468044068116685011121251479068488693170116651) (54981727823283099222705212504919383014540906805944845339778940605610447869079170149665018807641297896110949618189742647850743936821760996874499726249077952741376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54981727823283099222705212504919383014540906805944845339778940605610447869079170149665018807641297896110949618189742647850743936821760996874499726249077952741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (27490863911641549611352606252459691507270453402972422669889470302805223934539585074832509403820648948055474809094871323925371968410880498437249863124538976370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (758291248476240615140660270757456709107414860751381182506279859266150068499647145677472511436383088468044068116685011121251479068488693170116651 : Int) * (27490863911641549611352606252459691507270453402972422669889470302805223934539585074832509403820648948055474809094871323925371968410880498437249863124538976370688 : Int) = (758291248476240615140660270757456709107414860751381182506279859266150068499647145677472511436383088468044068116685011121251479068488693170116651 : Int) * 1 * 54981727823283099222705212504919383014540906805944845339778940605610447869079170149665018807641297896110949618189742647850743936821760996874499726249077952741376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogP6) / ((1 : Rat) - (q11EdgeS003G032082P00LogY ^ 2)))) = N3.frac (758291248476240615140660270757456709107414860751381182506279859266150068499647145677472511436383088468044068116685011121251479068488693170116651) (27490863911641549611352606252459691507270453402972422669889470302805223934539585074832509403820648948055474809094871323925371968410880498437249863124538976370688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G032082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G032082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G032082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G032082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((304093836207 : Int) * 1099511627776 - (1216375344827 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G032082P00LogUp - q11EdgeS003G032082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1216375344827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1216375344827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1216375344827 : Int) = (1 : Int) * 1099511627776 * (1216375344827 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G032082P00LogUp - q11EdgeS003G032082P00LogDown) / q11EdgeS003G032082P00LogDown) = N3.frac (1) (1216375344827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (27490863911641549611352606252459691507270453402972422669889470302805223934539585074832509403820648948055474809094871323925371968410880498437249863124538976370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((133226861876572558971528053536047838801416589310617118666563737906266091604658245113339943535253619622940486562526597473634927025195052312 : Int) * 27490863911641549611352606252459691507270453402972422669889470302805223934539585074832509403820648948055474809094871323925371968410880498437249863124538976370688 - (758291248476240615140660270757456709107414860751381182506279859266150068499647145677472511436383088468044068116685011121251479068488693170116651 : Int) * 1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865) * (10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880 : Int) = (1069080686711650630609240097561280829191600668800197205374520379516934285829364958308677949807233859714873249801131626709717870730008168299078173553610526274529109 : Int) * 1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865 * 27490863911641549611352606252459691507270453402972422669889470302805223934539585074832509403820648948055474809094871323925371968410880498437249863124538976370688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogP6) / ((1 : Rat) - (q11EdgeS003G032082P00LogY ^ 2))))) = N3.frac (1069080686711650630609240097561280829191600668800197205374520379516934285829364958308677949807233859714873249801131626709717870730008168299078173553610526274529109) (10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G032082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1009367237661552104985308972091386912374412971510351441183800322206498261909269357090999233290762886524329929495003267260672398361033343496164436083121061888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1069080686711650630609240097561280829191600668800197205374520379516934285829364958308677949807233859714873249801131626709717870730008168299078173553610526274529109 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880) * (1009367237661552104985308972091386912374412971510351441183800322206498261909269357090999233290762886524329929495003267260672398361033343496164436083121061888000000000000000000000 : Int) = (1501235589177655945738206826969273237686326928978176597723252133289928354169749139616552962044700937119891612987808501510396318166204056608266245670815830321236021994560721851717 : Int) * 10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogP6) / ((1 : Rat) - (q11EdgeS003G032082P00LogY ^ 2))))) + ((q11EdgeS003G032082P00LogK : Rat) * L2.lo)) = N3.frac (1501235589177655945738206826969273237686326928978176597723252133289928354169749139616552962044700937119891612987808501510396318166204056608266245670815830321236021994560721851717) (1009367237661552104985308972091386912374412971510351441183800322206498261909269357090999233290762886524329929495003267260672398361033343496164436083121061888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (27490863911641549611352606252459691507270453402972422669889470302805223934539585074832509403820648948055474809094871323925371968410880498437249863124538976370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((133226861876572558971528053536047838801416589310617118666563737906266091604658245113339943535253619622940486562526597473634927025195052312 : Int) * 27490863911641549611352606252459691507270453402972422669889470302805223934539585074832509403820648948055474809094871323925371968410880498437249863124538976370688 + (758291248476240615140660270757456709107414860751381182506279859266150068499647145677472511436383088468044068116685011121251479068488693170116651 : Int) * 1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865) * (10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880 : Int) = (1069080686711651214493501424266554487500009152041863218083963158080444815664856593244230694535536031368707055816109747103650320577466731662717056289904267264350379 : Int) * 1318956376518594616591340052002861789973833026923734405163315915447317392534693272699281105522978383784342956733199404400454092165185096865 * 27490863911641549611352606252459691507270453402972422669889470302805223934539585074832509403820648948055474809094871323925371968410880498437249863124538976370688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogP6) / ((1 : Rat) - (q11EdgeS003G032082P00LogY ^ 2))))) = N3.frac (1069080686711651214493501424266554487500009152041863218083963158080444815664856593244230694535536031368707055816109747103650320577466731662717056289904267264350379) (10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1216375344827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1069080686711651214493501424266554487500009152041863218083963158080444815664856593244230694535536031368707055816109747103650320577466731662717056289904267264350379 : Int) * 1216375344827 + (1 : Int) * 10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880) * (10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880 : Int) = (1069080686720352461728570392531475777002986018376090111211236824778223691152747838420860713840446810746778480535268054507452485476303153520097674254686501571483819 : Int) * 10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880 * 1216375344827 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogP6) / ((1 : Rat) - (q11EdgeS003G032082P00LogY ^ 2))))) + ((q11EdgeS003G032082P00LogUp - q11EdgeS003G032082P00LogDown) / q11EdgeS003G032082P00LogDown)) = N3.frac (1069080686720352461728570392531475777002986018376090111211236824778223691152747838420860713840446810746778480535268054507452485476303153520097674254686501571483819) (10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G032082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1009367237661552104985308972091386912374412971510351441183800322206498261909269357090999233290762886524329929495003267260672398361033343496164436083121061888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1069080686720352461728570392531475777002986018376090111211236824778223691152747838420860713840446810746778480535268054507452485476303153520097674254686501571483819 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880) * (1009367237661552104985308972091386912374412971510351441183800322206498261909269357090999233290762886524329929495003267260672398361033343496164436083121061888000000000000000000000 : Int) = (1501235589178485817024646556677197025853529578704117957080829904894616824130839015051937978148713276858692259099781150845088064911246670223344412357517829344745180357388585069243 : Int) * 10583982605981996600370753407196981230299124560144382727907446066580011214797740253810516120470949845001357801501525459711268207838188991898341197302947505902714880 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogP6) / ((1 : Rat) - (q11EdgeS003G032082P00LogY ^ 2))))) + ((q11EdgeS003G032082P00LogUp - q11EdgeS003G032082P00LogDown) / q11EdgeS003G032082P00LogDown)) + ((q11EdgeS003G032082P00LogK : Rat) * L2.hi)) = N3.frac (1501235589178485817024646556677197025853529578704117957080829904894616824130839015051937978148713276858692259099781150845088064911246670223344412357517829344745180357388585069243) (1009367237661552104985308972091386912374412971510351441183800322206498261909269357090999233290762886524329929495003267260672398361033343496164436083121061888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1009367237661552104985308972091386912374412971510351441183800322206498261909269357090999233290762886524329929495003267260672398361033343496164436083121061888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1635307670730 : Int) * 1009367237661552104985308972091386912374412971510351441183800322206498261909269357090999233290762886524329929495003267260672398361033343496164436083121061888000000000000000000000 ≤ (1501235589177655945738206826969273237686326928978176597723252133289928354169749139616552962044700937119891612987808501510396318166204056608266245670815830321236021994560721851717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499793266646482256205085933999179687607429977103389921141476086956758576725070930950143860971366188416630180877362876416115043752610694562358269741779385286397501254931570491392 rfl
  have hInt114 : (1501235589177655945738206826969273237686326928978176597723252133289928354169749139616552962044700937119891612987808501510396318166204056608266245670815830321236021994560721851717 : Int) * 1099511627776 < ((1635307670730 : Int)+1) * 1009367237661552104985308972091386912374412971510351441183800322206498261909269357090999233290762886524329929495003267260672398361033343496164436083121061888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509573971015069848780223038092207224766982994406961520042324235249739685184198426140855372319396698107699748617640390844557354608422648933806166341341676601602498745068429508607 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogP6) / ((1 : Rat) - (q11EdgeS003G032082P00LogY ^ 2))))) + ((q11EdgeS003G032082P00LogK : Rat) * L2.lo))) = N3.frac (1635307670730) 1099511627776 := root129_rdn_cert (1635307670730 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1009367237661552104985308972091386912374412971510351441183800322206498261909269357090999233290762886524329929495003267260672398361033343496164436083121061888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1635307670732 : Int)-1) * 1009367237661552104985308972091386912374412971510351441183800322206498261909269357090999233290762886524329929495003267260672398361033343496164436083121061888000000000000000000000 < (1501235589178485817024646556677197025853529578704117957080829904894616824130839015051937978148713276858692259099781150845088064911246670223344412357517829344745180357388585069243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402879157982840518096526334980985831863161326765543777543446965047068637809057339661726018679632374427873483760525499989996399791592302239765393030375526555024598044820602093567 rfl
  have hInt118 : (1501235589178485817024646556677197025853529578704117957080829904894616824130839015051937978148713276858692259099781150845088064911246670223344412357517829344745180357388585069243 : Int) * 1099511627776 ≤ (1635307670732 : Int) * 1009367237661552104985308972091386912374412971510351441183800322206498261909269357090999233290762886524329929495003267260672398361033343496164436083121061888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 606488079678711586888782637110401080511251644744807663640353357159429624100212017429273214611130512096456445734477767270675998569441041256399043052745535332975401955179397906432 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogP6) / ((1 : Rat) - (q11EdgeS003G032082P00LogY ^ 2))))) + ((q11EdgeS003G032082P00LogUp - q11EdgeS003G032082P00LogDown) / q11EdgeS003G032082P00LogDown)) + ((q11EdgeS003G032082P00LogK : Rat) * L2.hi))) = N3.frac (1635307670732) 1099511627776 := root129_rup_cert (1635307670732 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G032082P00LogPositive.lo = N3.frac (817653835365) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G032082P00LogPositive.hi = N3.frac (408826917683) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1635307670730 : Int) * 549755813888 = (817653835365 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogP6) / ((1 : Rat) - (q11EdgeS003G032082P00LogY ^ 2))))) + ((q11EdgeS003G032082P00LogK : Rat) * L2.lo))) = q11EdgeS003G032082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1635307670732 : Int) * 274877906944 = (408826917683 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P00LogY * q11EdgeS003G032082P00LogP6) / ((1 : Rat) - (q11EdgeS003G032082P00LogY ^ 2))))) + ((q11EdgeS003G032082P00LogUp - q11EdgeS003G032082P00LogDown) / q11EdgeS003G032082P00LogDown)) + ((q11EdgeS003G032082P00LogK : Rat) * L2.hi))) = q11EdgeS003G032082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G032082P00LogValue : QI := ⟨((817653835365 : Rat) / 549755813888), ((408826917683 : Rat) / 274877906944)⟩
theorem q11EdgeS003G032082P00LogValue_exact : logI q11EdgeS003G032082P00LogArgument = q11EdgeS003G032082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082P00LogArgument q11EdgeS003G032082P00LogK q11EdgeS003G032082P00LogPositive q11EdgeS003G032082P00LogValue q11EdgeS003G032082P00LogK_exact q11EdgeS003G032082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P00LogArgument = N3.frac (7490670038529919861067455077303230765579761) (1692750276922759972597369339463394025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt7 : (0 : Int) * 1692750276922759972597369339463394025000000 < (7490670038529919861067455077303230765579761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7490670038529919861067455077303230765579760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P00LogPositive.lo = N3.frac (817653835365) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G032082P00LogPositive.hi = N3.frac (408826917683) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G032082P00LogValue.lo = N3.frac (817653835365) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G032082P00LogValue.hi = N3.frac (408826917683) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (817653835365 : Int) * 549755813888 = (817653835365 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G032082P00LogPositive.lo = q11EdgeS003G032082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (408826917683 : Int) * 274877906944 = (408826917683 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G032082P00LogPositive.hi = q11EdgeS003G032082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082P00AtanMagnitude : Rat := ((2675066841004089787431 : Rat) / 578521766825000000000)
def q11EdgeS003G032082P00AtanReduced : Rat := ((578521766825000000000 : Rat) / 2675066841004089787431)
def q11EdgeS003G032082P00AtanRatio : Rat := ((-360979773704089787431 : Rat) / 11278789130841359149724)
def q11EdgeS003G032082P00AtanDown : Rat := ((-17595038527 : Rat) / 549755813888)
def q11EdgeS003G032082P00AtanUp : Rat := ((-35190077053 : Rat) / 1099511627776)
def q11EdgeS003G032082P00AtanIndex : Nat := 1
theorem q11EdgeS003G032082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082P00AtanArgument = q11EdgeS003G032082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082P00AtanArgument = N3.frac (2675066841004089787431) (578521766825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (0 : Int) * 578521766825000000000 ≤ (2675066841004089787431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2675066841004089787431 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082P00AtanMagnitude = N3.frac (2675066841004089787431) (578521766825000000000) := rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2675066841004089787431 : Int) * 578521766825000000000 = (2675066841004089787431 : Int) * 578521766825000000000 := rfl
  have hBridge11 : q11EdgeS003G032082P00AtanArgument = q11EdgeS003G032082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082P00AtanMagnitude = q11EdgeS003G032082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G032082P00AtanMagnitude = N3.frac (2675066841004089787431) (578521766825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (1 : Int) * 578521766825000000000 < (2675066841004089787431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096545074179089787430 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2675066841004089787431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2675066841004089787431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 578521766825000000000 * (2675066841004089787431 : Int) = (578521766825000000000 : Int) * 1 * (2675066841004089787431 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082P00AtanMagnitude) = N3.frac (578521766825000000000) (2675066841004089787431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082P00AtanReduced = N3.frac (578521766825000000000) (2675066841004089787431) := rfl
  have hInt14 : (2675066841004089787431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2675066841004089787431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (578521766825000000000 : Int) * 2675066841004089787431 = (578521766825000000000 : Int) * 2675066841004089787431 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082P00AtanMagnitude) = q11EdgeS003G032082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082P00AtanIndex_exact : atIdx q11EdgeS003G032082P00AtanReduced = q11EdgeS003G032082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G032082P00AtanReduced = N3.frac (578521766825000000000) (2675066841004089787431) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2675066841004089787431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2675066841004089787430 rfl
  have hInt12 : (1 : Int) * 2675066841004089787431 ≤ (578521766825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1953107293595910212569 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2675066841004089787431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2675066841004089787430 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (578521766825000000000 : Int) * 8 < (3 : Int) * 2675066841004089787431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3397026388412269362292 rfl
  have hBridge25 : q11EdgeS003G032082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G032082P00AtanIndex]
theorem q11EdgeS003G032082P00AtanRatio_exact : (q11EdgeS003G032082P00AtanReduced - (q11EdgeS003G032082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082P00AtanReduced * ((q11EdgeS003G032082P00AtanIndex : Rat) / 4)) = q11EdgeS003G032082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G032082P00AtanReduced = N3.frac (578521766825000000000) (2675066841004089787431) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G032082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G032082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G032082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2675066841004089787431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10700267364016359149724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((578521766825000000000 : Int) * 4 - (1 : Int) * 2675066841004089787431) * (10700267364016359149724 : Int) = (-360979773704089787431 : Int) * 2675066841004089787431 * 4 := rfl
  have hBridge16 : (q11EdgeS003G032082P00AtanReduced - ((q11EdgeS003G032082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-360979773704089787431) (10700267364016359149724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2675066841004089787431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2675066841004089787431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578521766825000000000 : Int) * (1 : Int) * (2675066841004089787431 : Int) = (144630441706250000000 : Int) * 2675066841004089787431 * 4 := rfl
  have hBridge22 : (q11EdgeS003G032082P00AtanReduced * ((q11EdgeS003G032082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (144630441706250000000) (2675066841004089787431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2675066841004089787431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2675066841004089787431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2675066841004089787431 + (144630441706250000000 : Int) * 1) * (2675066841004089787431 : Int) = (2819697282710339787431 : Int) * 1 * 2675066841004089787431 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082P00AtanReduced * ((q11EdgeS003G032082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2819697282710339787431) (2675066841004089787431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10700267364016359149724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2675066841004089787431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11278789130841359149724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2819697282710339787431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-360979773704089787431 : Int) * 2675066841004089787431 * (11278789130841359149724 : Int) = (-360979773704089787431 : Int) * 10700267364016359149724 * (2819697282710339787431 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082P00AtanReduced - ((q11EdgeS003G032082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P00AtanReduced * ((q11EdgeS003G032082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-360979773704089787431) (11278789130841359149724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082P00AtanRatio = N3.frac (-360979773704089787431) (11278789130841359149724) := rfl
  have hInt35 : (11278789130841359149724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11278789130841359149724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-360979773704089787431 : Int) * 11278789130841359149724 = (-360979773704089787431 : Int) * 11278789130841359149724 := rfl
  have hBridge38 : ((q11EdgeS003G032082P00AtanReduced - ((q11EdgeS003G032082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P00AtanReduced * ((q11EdgeS003G032082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082P00AtanDown_exact : rdn q11EdgeS003G032082P00AtanRatio = q11EdgeS003G032082P00AtanDown := by
  have hBridge1 : q11EdgeS003G032082P00AtanRatio = N3.frac (-360979773704089787431) (11278789130841359149724) := rfl
  have hInt2 : 0 < (11278789130841359149724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-35190077054 : Int) * 11278789130841359149724 ≤ (-360979773704089787431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10529233202158847549640 rfl
  have hInt4 : (-360979773704089787431 : Int) * 1099511627776 < ((-35190077054 : Int)+1) * 11278789130841359149724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749555928682511600083 rfl
  have hBridge5 : (rdn q11EdgeS003G032082P00AtanRatio) = N3.frac (-35190077054) 1099511627776 := root129_rdn_cert (-35190077054 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-35190077054 : Int) * 549755813888 = (-17595038527 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082P00AtanRatio) = q11EdgeS003G032082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082P00AtanUp_exact : rup q11EdgeS003G032082P00AtanRatio = q11EdgeS003G032082P00AtanUp := by
  have hBridge1 : q11EdgeS003G032082P00AtanRatio = N3.frac (-360979773704089787431) (11278789130841359149724) := rfl
  have hInt2 : 0 < (11278789130841359149724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-35190077053 : Int)-1) * 11278789130841359149724 < (-360979773704089787431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10529233202158847549639 rfl
  have hInt4 : (-360979773704089787431 : Int) * 1099511627776 ≤ (-35190077053 : Int) * 11278789130841359149724 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 749555928682511600084 rfl
  have hBridge5 : (rup q11EdgeS003G032082P00AtanRatio) = N3.frac (-35190077053) 1099511627776 := root129_rup_cert (-35190077053 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P00AtanUp = N3.frac (-35190077053) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-35190077053 : Int) * 1099511627776 = (-35190077053 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082P00AtanRatio) = q11EdgeS003G032082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082P00AtanH0 : Rat := ((794073387320596849332362145926802763097823670318485747973444543947380471278409842618197666932231088820617184724193474287 : Rat) / (315 * 2 ^ 390))
def q11EdgeS003G032082P00AtanH1 : Rat := ((875550383046648123822989107908826381216970856369173841535636298803767005079345480767704831694737 : Rat) / (315 * 2 ^ 312))
def q11EdgeS003G032082P00AtanH2 : Rat := ((1737968549920866949066994927633193756374757382784674088991277444366211567 : Rat) / (315 * 2 ^ 234))
def q11EdgeS003G032082P00AtanH3 : Rat := ((821440254837929371657381745042242279896346223645 : Rat) / (63 * 2 ^ 156))
def q11EdgeS003G032082P00AtanH4 : Rat := ((301978157773939154679493 : Rat) / (9 * 2 ^ 78))
def q11EdgeS003G032082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P00AtanP1 : Rat := ((309585380766614329729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G032082P00AtanP2 : Rat := ((95843107984409577752893054585843933213441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G032082P00AtanP3 : Rat := ((29671625079209173190881259034161255716523909644803113308687489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G032082P00AtanP4 : Rat := ((9185901348111194953852913952084957901578383811295983481006370760622718852463060481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G032082P00AtanP5 : Rat := ((2843820766539560176981618049672722199675268975787610395092854869469828575606590034703948931373803339649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G032082P00AtanP6 : Rat := ((880405334841154773233857392762012313324646179390292990787978882946369084589711325475212036469811487925078797994479865125121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G032082P00AtanH6_exact : hsum (-q11EdgeS003G032082P00AtanDown ^ 2) 6 0 = q11EdgeS003G032082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17595038527 : Int) * (-17595038527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00AtanDown ^ 2) = (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) := pow_two q11EdgeS003G032082P00AtanDown
  have hBridge8 : (q11EdgeS003G032082P00AtanDown ^ 2) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P00AtanDown ^ 2)) = N3.frac (-309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082P00AtanH5_exact : hsum (-q11EdgeS003G032082P00AtanDown ^ 2) 5 1 = q11EdgeS003G032082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17595038527 : Int) * (-17595038527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00AtanDown ^ 2) = (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) := pow_two q11EdgeS003G032082P00AtanDown
  have hBridge8 : (q11EdgeS003G032082P00AtanDown ^ 2) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P00AtanDown ^ 2)) = N3.frac (-309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-309585380766614329729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH6)) = q11EdgeS003G032082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P00AtanDown ^ 2) 5 0 q11EdgeS003G032082P00AtanH6 q11EdgeS003G032082P00AtanH5 q11EdgeS003G032082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6126f289d8bc66fa : q11EdgeS003G032082P00AtanH4 = N3.frac (301978157773939154679493) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanH4_exact : hsum (-q11EdgeS003G032082P00AtanDown ^ 2) 4 2 = q11EdgeS003G032082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17595038527 : Int) * (-17595038527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00AtanDown ^ 2) = (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) := pow_two q11EdgeS003G032082P00AtanDown
  have hBridge8 : (q11EdgeS003G032082P00AtanDown ^ 2) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P00AtanDown ^ 2)) = N3.frac (-309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P00AtanH4 = N3.frac (301978157773939154679493) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6126f289d8bc66fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-309585380766614329729 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-28144125524237666339 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH5) = N3.frac (-28144125524237666339) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-28144125524237666339 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301978157773939154679493 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH5)) = N3.frac (301978157773939154679493) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301978157773939154679493 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301978157773939154679493 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH5)) = q11EdgeS003G032082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P00AtanDown ^ 2) 4 1 q11EdgeS003G032082P00AtanH5 q11EdgeS003G032082P00AtanH4 q11EdgeS003G032082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_742ddff0a1b944b0 : q11EdgeS003G032082P00AtanH3 = N3.frac (821440254837929371657381745042242279896346223645) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanH3_exact : hsum (-q11EdgeS003G032082P00AtanDown ^ 2) 3 3 = q11EdgeS003G032082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17595038527 : Int) * (-17595038527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00AtanDown ^ 2) = (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) := pow_two q11EdgeS003G032082P00AtanDown
  have hBridge8 : (q11EdgeS003G032082P00AtanDown ^ 2) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P00AtanDown ^ 2)) = N3.frac (-309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P00AtanH3 = N3.frac (821440254837929371657381745042242279896346223645) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_742ddff0a1b944b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P00AtanH4 = N3.frac (301978157773939154679493) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6126f289d8bc66fa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-309585380766614329729 : Int) * (301978157773939154679493 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-93488022957645690312996194380988380016547397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH4) = N3.frac (-93488022957645690312996194380988380016547397) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-93488022957645690312996194380988380016547397 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821440254837929371657381745042242279896346223645 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH4)) = N3.frac (821440254837929371657381745042242279896346223645) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821440254837929371657381745042242279896346223645 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821440254837929371657381745042242279896346223645 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH4)) = q11EdgeS003G032082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P00AtanDown ^ 2) 3 2 q11EdgeS003G032082P00AtanH4 q11EdgeS003G032082P00AtanH3 q11EdgeS003G032082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5c2eb2b86f54116b : q11EdgeS003G032082P00AtanH2 = N3.frac (1737968549920866949066994927633193756374757382784674088991277444366211567) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanH2_exact : hsum (-q11EdgeS003G032082P00AtanDown ^ 2) 2 4 = q11EdgeS003G032082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17595038527 : Int) * (-17595038527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00AtanDown ^ 2) = (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) := pow_two q11EdgeS003G032082P00AtanDown
  have hBridge8 : (q11EdgeS003G032082P00AtanDown ^ 2) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P00AtanDown ^ 2)) = N3.frac (-309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P00AtanH2 = N3.frac (1737968549920866949066994927633193756374757382784674088991277444366211567) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5c2eb2b86f54116b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P00AtanH3 = N3.frac (821440254837929371657381745042242279896346223645) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_742ddff0a1b944b0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-309585380766614329729 : Int) * (821440254837929371657381745042242279896346223645 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-254305894071025073312709932123331528584415640452664581935732006242205 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH3) = N3.frac (-254305894071025073312709932123331528584415640452664581935732006242205) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-254305894071025073312709932123331528584415640452664581935732006242205 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1737968549920866949066994927633193756374757382784674088991277444366211567 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH3)) = N3.frac (1737968549920866949066994927633193756374757382784674088991277444366211567) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1737968549920866949066994927633193756374757382784674088991277444366211567 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1737968549920866949066994927633193756374757382784674088991277444366211567 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH3)) = q11EdgeS003G032082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P00AtanDown ^ 2) 2 3 q11EdgeS003G032082P00AtanH3 q11EdgeS003G032082P00AtanH2 q11EdgeS003G032082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_da41baedfe676b1e : q11EdgeS003G032082P00AtanH1 = N3.frac (875550383046648123822989107908826381216970856369173841535636298803767005079345480767704831694737) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanH1_exact : hsum (-q11EdgeS003G032082P00AtanDown ^ 2) 1 5 = q11EdgeS003G032082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17595038527 : Int) * (-17595038527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00AtanDown ^ 2) = (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) := pow_two q11EdgeS003G032082P00AtanDown
  have hBridge8 : (q11EdgeS003G032082P00AtanDown ^ 2) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P00AtanDown ^ 2)) = N3.frac (-309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P00AtanH1 = N3.frac (875550383046648123822989107908826381216970856369173841535636298803767005079345480767704831694737) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_da41baedfe676b1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P00AtanH2 = N3.frac (1737968549920866949066994927633193756374757382784674088991277444366211567) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5c2eb2b86f54116b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-309585380766614329729 : Int) * (1737968549920866949066994927633193756374757382784674088991277444366211567 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-538049655287652159344013762278978288044670378672021137954985654565304322870369827650711775343 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH2) = N3.frac (-538049655287652159344013762278978288044670378672021137954985654565304322870369827650711775343) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-538049655287652159344013762278978288044670378672021137954985654565304322870369827650711775343 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875550383046648123822989107908826381216970856369173841535636298803767005079345480767704831694737 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH2)) = N3.frac (875550383046648123822989107908826381216970856369173841535636298803767005079345480767704831694737) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875550383046648123822989107908826381216970856369173841535636298803767005079345480767704831694737 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875550383046648123822989107908826381216970856369173841535636298803767005079345480767704831694737 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH2)) = q11EdgeS003G032082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P00AtanDown ^ 2) 1 4 q11EdgeS003G032082P00AtanH2 q11EdgeS003G032082P00AtanH1 q11EdgeS003G032082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e645dcbf2231c9a8 : q11EdgeS003G032082P00AtanH0 = N3.frac (794073387320596849332362145926802763097823670318485747973444543947380471278409842618197666932231088820617184724193474287) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanH0_exact : hsum (-q11EdgeS003G032082P00AtanDown ^ 2) 0 6 = q11EdgeS003G032082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17595038527 : Int) * (-17595038527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P00AtanDown ^ 2) = (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) := pow_two q11EdgeS003G032082P00AtanDown
  have hBridge8 : (q11EdgeS003G032082P00AtanDown ^ 2) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P00AtanDown ^ 2)) = N3.frac (-309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P00AtanH0 = N3.frac (794073387320596849332362145926802763097823670318485747973444543947380471278409842618197666932231088820617184724193474287) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e645dcbf2231c9a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P00AtanH1 = N3.frac (875550383046648123822989107908826381216970856369173841535636298803767005079345480767704831694737) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_da41baedfe676b1e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-309585380766614329729 : Int) * (875550383046648123822989107908826381216970856369173841535636298803767005079345480767704831694737 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-271057598715851587183302492092491212583873374097656852393051082213279634973923307913940766248810498044435560391936273 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH1) = N3.frac (-271057598715851587183302492092491212583873374097656852393051082213279634973923307913940766248810498044435560391936273) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-271057598715851587183302492092491212583873374097656852393051082213279634973923307913940766248810498044435560391936273 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794073387320596849332362145926802763097823670318485747973444543947380471278409842618197666932231088820617184724193474287 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH1)) = N3.frac (794073387320596849332362145926802763097823670318485747973444543947380471278409842618197666932231088820617184724193474287) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794073387320596849332362145926802763097823670318485747973444543947380471278409842618197666932231088820617184724193474287 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794073387320596849332362145926802763097823670318485747973444543947380471278409842618197666932231088820617184724193474287 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P00AtanDown ^ 2)) * q11EdgeS003G032082P00AtanH1)) = q11EdgeS003G032082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P00AtanDown ^ 2) 0 5 q11EdgeS003G032082P00AtanH1 q11EdgeS003G032082P00AtanH0 q11EdgeS003G032082P00AtanH1_exact hBridge33
theorem q11EdgeS003G032082P00AtanP0_exact : (q11EdgeS003G032082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G032082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_673c9b5bb409f6b7 : q11EdgeS003G032082P00AtanP1 = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanP1_exact : (q11EdgeS003G032082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G032082P00AtanP1 = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_673c9b5bb409f6b7
  have hBridge2 : q11EdgeS003G032082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17595038527 : Int) * (-17595038527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P00AtanDown ^ 2) = (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) := pow_two q11EdgeS003G032082P00AtanDown
  have hBridge10 : (q11EdgeS003G032082P00AtanDown ^ 2) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (309585380766614329729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P00AtanP0 * (q11EdgeS003G032082P00AtanDown ^ 2)) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (309585380766614329729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (309585380766614329729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P00AtanP0 * (q11EdgeS003G032082P00AtanDown ^ 2)) = q11EdgeS003G032082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P00AtanDown ^ 2) 0 q11EdgeS003G032082P00AtanP0 q11EdgeS003G032082P00AtanP1 q11EdgeS003G032082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_77a0ce3cbf32c025 : q11EdgeS003G032082P00AtanP2 = N3.frac (95843107984409577752893054585843933213441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanP2_exact : (q11EdgeS003G032082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G032082P00AtanP2 = N3.frac (95843107984409577752893054585843933213441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_77a0ce3cbf32c025
  have hBridge2 : q11EdgeS003G032082P00AtanP1 = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_673c9b5bb409f6b7
  have hBridge3 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17595038527 : Int) * (-17595038527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P00AtanDown ^ 2) = (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) := pow_two q11EdgeS003G032082P00AtanDown
  have hBridge10 : (q11EdgeS003G032082P00AtanDown ^ 2) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (309585380766614329729 : Int) * (309585380766614329729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (95843107984409577752893054585843933213441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P00AtanP1 * (q11EdgeS003G032082P00AtanDown ^ 2)) = N3.frac (95843107984409577752893054585843933213441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95843107984409577752893054585843933213441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (95843107984409577752893054585843933213441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P00AtanP1 * (q11EdgeS003G032082P00AtanDown ^ 2)) = q11EdgeS003G032082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P00AtanDown ^ 2) 1 q11EdgeS003G032082P00AtanP1 q11EdgeS003G032082P00AtanP2 q11EdgeS003G032082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_895c4db9b0a35670 : q11EdgeS003G032082P00AtanP3 = N3.frac (29671625079209173190881259034161255716523909644803113308687489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanP3_exact : (q11EdgeS003G032082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G032082P00AtanP3 = N3.frac (29671625079209173190881259034161255716523909644803113308687489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_895c4db9b0a35670
  have hBridge2 : q11EdgeS003G032082P00AtanP2 = N3.frac (95843107984409577752893054585843933213441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_77a0ce3cbf32c025
  have hBridge3 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17595038527 : Int) * (-17595038527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P00AtanDown ^ 2) = (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) := pow_two q11EdgeS003G032082P00AtanDown
  have hBridge10 : (q11EdgeS003G032082P00AtanDown ^ 2) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95843107984409577752893054585843933213441 : Int) * (309585380766614329729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (29671625079209173190881259034161255716523909644803113308687489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P00AtanP2 * (q11EdgeS003G032082P00AtanDown ^ 2)) = N3.frac (29671625079209173190881259034161255716523909644803113308687489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29671625079209173190881259034161255716523909644803113308687489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (29671625079209173190881259034161255716523909644803113308687489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P00AtanP2 * (q11EdgeS003G032082P00AtanDown ^ 2)) = q11EdgeS003G032082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P00AtanDown ^ 2) 2 q11EdgeS003G032082P00AtanP2 q11EdgeS003G032082P00AtanP3 q11EdgeS003G032082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1964134f4b8ad947 : q11EdgeS003G032082P00AtanP4 = N3.frac (9185901348111194953852913952084957901578383811295983481006370760622718852463060481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanP4_exact : (q11EdgeS003G032082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G032082P00AtanP4 = N3.frac (9185901348111194953852913952084957901578383811295983481006370760622718852463060481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1964134f4b8ad947
  have hBridge2 : q11EdgeS003G032082P00AtanP3 = N3.frac (29671625079209173190881259034161255716523909644803113308687489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_895c4db9b0a35670
  have hBridge3 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17595038527 : Int) * (-17595038527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P00AtanDown ^ 2) = (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) := pow_two q11EdgeS003G032082P00AtanDown
  have hBridge10 : (q11EdgeS003G032082P00AtanDown ^ 2) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29671625079209173190881259034161255716523909644803113308687489 : Int) * (309585380766614329729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9185901348111194953852913952084957901578383811295983481006370760622718852463060481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P00AtanP3 * (q11EdgeS003G032082P00AtanDown ^ 2)) = N3.frac (9185901348111194953852913952084957901578383811295983481006370760622718852463060481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9185901348111194953852913952084957901578383811295983481006370760622718852463060481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9185901348111194953852913952084957901578383811295983481006370760622718852463060481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P00AtanP3 * (q11EdgeS003G032082P00AtanDown ^ 2)) = q11EdgeS003G032082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P00AtanDown ^ 2) 3 q11EdgeS003G032082P00AtanP3 q11EdgeS003G032082P00AtanP4 q11EdgeS003G032082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_874d0a90b137f98c : q11EdgeS003G032082P00AtanP5 = N3.frac (2843820766539560176981618049672722199675268975787610395092854869469828575606590034703948931373803339649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanP5_exact : (q11EdgeS003G032082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G032082P00AtanP5 = N3.frac (2843820766539560176981618049672722199675268975787610395092854869469828575606590034703948931373803339649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_874d0a90b137f98c
  have hBridge2 : q11EdgeS003G032082P00AtanP4 = N3.frac (9185901348111194953852913952084957901578383811295983481006370760622718852463060481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1964134f4b8ad947
  have hBridge3 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17595038527 : Int) * (-17595038527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P00AtanDown ^ 2) = (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) := pow_two q11EdgeS003G032082P00AtanDown
  have hBridge10 : (q11EdgeS003G032082P00AtanDown ^ 2) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9185901348111194953852913952084957901578383811295983481006370760622718852463060481 : Int) * (309585380766614329729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2843820766539560176981618049672722199675268975787610395092854869469828575606590034703948931373803339649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P00AtanP4 * (q11EdgeS003G032082P00AtanDown ^ 2)) = N3.frac (2843820766539560176981618049672722199675268975787610395092854869469828575606590034703948931373803339649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2843820766539560176981618049672722199675268975787610395092854869469828575606590034703948931373803339649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2843820766539560176981618049672722199675268975787610395092854869469828575606590034703948931373803339649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P00AtanP4 * (q11EdgeS003G032082P00AtanDown ^ 2)) = q11EdgeS003G032082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P00AtanDown ^ 2) 4 q11EdgeS003G032082P00AtanP4 q11EdgeS003G032082P00AtanP5 q11EdgeS003G032082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d5246b366bf863dc : q11EdgeS003G032082P00AtanP6 = N3.frac (880405334841154773233857392762012313324646179390292990787978882946369084589711325475212036469811487925078797994479865125121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanP6_exact : (q11EdgeS003G032082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G032082P00AtanP6 = N3.frac (880405334841154773233857392762012313324646179390292990787978882946369084589711325475212036469811487925078797994479865125121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d5246b366bf863dc
  have hBridge2 : q11EdgeS003G032082P00AtanP5 = N3.frac (2843820766539560176981618049672722199675268975787610395092854869469828575606590034703948931373803339649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_874d0a90b137f98c
  have hBridge3 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17595038527 : Int) * (-17595038527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309585380766614329729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P00AtanDown ^ 2) = (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanDown) := pow_two q11EdgeS003G032082P00AtanDown
  have hBridge10 : (q11EdgeS003G032082P00AtanDown ^ 2) = N3.frac (309585380766614329729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2843820766539560176981618049672722199675268975787610395092854869469828575606590034703948931373803339649 : Int) * (309585380766614329729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (880405334841154773233857392762012313324646179390292990787978882946369084589711325475212036469811487925078797994479865125121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P00AtanP5 * (q11EdgeS003G032082P00AtanDown ^ 2)) = N3.frac (880405334841154773233857392762012313324646179390292990787978882946369084589711325475212036469811487925078797994479865125121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (880405334841154773233857392762012313324646179390292990787978882946369084589711325475212036469811487925078797994479865125121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (880405334841154773233857392762012313324646179390292990787978882946369084589711325475212036469811487925078797994479865125121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P00AtanP5 * (q11EdgeS003G032082P00AtanDown ^ 2)) = q11EdgeS003G032082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P00AtanDown ^ 2) 5 q11EdgeS003G032082P00AtanP5 q11EdgeS003G032082P00AtanP6 q11EdgeS003G032082P00AtanP5_exact hBridge19
def q11EdgeS003G032082P00AtanSeries : QI := ⟨((-54895137532488706399673792922130130906370843652421248238998205111846273305534056255914049058738858046555244968212120946162463381806347573981311736492614533 : Rat) / (4095 * 2 ^ 507)), ((-54895137530928213187577697856463698809416458885591288484740238228468081805733415349155866635434983398564002410240777014107245230099574160203457624522071163 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS003G032082P00AtanShifted : QI := ⟨((34850545523822300632052653271341400635051111869597072558171337114414089240349179844102435735243572135314664903343176992270028228809295433566574652739245430420304967878027 : Rat) / (390529632568359375 * 2 ^ 507)), ((34850545523971120862110146090911571566116348131900259785182990735428308255462225051484706682199331477257115642360514388708592117398332106866195924478511439297645796014709 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS003G032082P00AtanPositive : QI := ⟨((222178185149640572696716299086927100940646711326683797364672548223562915490372976171533381338262841723722518879100035753450379112401606807008801545099513065135558657688971 : Rat) / (390529632568359375 * 2 ^ 507)), ((222178185149789392927591939766564087115712436590971177617094794445806770144703189234894269710528485239386099441608253125690510443098941728036861822304806947825972015151733 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS003G032082P00AtanValue : QI := ⟨((186616250813 : Rat) / 137438953472), ((746465003253 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_caed517d3248ef56 : q11EdgeS003G032082P00AtanSeries.lo = N3.frac (-54895137532488706399673792922130130906370843652421248238998205111846273305534056255914049058738858046555244968212120946162463381806347573981311736492614533) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0595fb2bb3da4c9a : q11EdgeS003G032082P00AtanSeries.hi = N3.frac (-54895137530928213187577697856463698809416458885591288484740238228468081805733415349155866635434983398564002410240777014107245230099574160203457624522071163) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanSeries_exact : atser q11EdgeS003G032082P00AtanRatio = q11EdgeS003G032082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082P00AtanRatio q11EdgeS003G032082P00AtanDown q11EdgeS003G032082P00AtanUp q11EdgeS003G032082P00AtanH0 q11EdgeS003G032082P00AtanP6 q11EdgeS003G032082P00AtanSeries
    q11EdgeS003G032082P00AtanDown_exact q11EdgeS003G032082P00AtanUp_exact q11EdgeS003G032082P00AtanH0_exact q11EdgeS003G032082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P00AtanDown = N3.frac (-17595038527) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G032082P00AtanUp = N3.frac (-35190077053) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082P00AtanH0 = N3.frac (794073387320596849332362145926802763097823670318485747973444543947380471278409842618197666932231088820617184724193474287) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e645dcbf2231c9a8
  have hBridge7 : q11EdgeS003G032082P00AtanP6 = N3.frac (880405334841154773233857392762012313324646179390292990787978882946369084589711325475212036469811487925078797994479865125121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d5246b366bf863dc
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-17595038527 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17595038526 rfl
  have hBridge11 : q11EdgeS003G032082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-17595038527 : Int) * (794073387320596849332362145926802763097823670318485747973444543947380471278409842618197666932231088820617184724193474287 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (-13971751843171294864637726185498490738636261349106303095893168923652104052871038124163194500974119905865918357140460049081748855249 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanH0) = N3.frac (-13971751843171294864637726185498490738636261349106303095893168923652104052871038124163194500974119905865918357140460049081748855249) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G032082P00AtanDown) = N3.frac (17595038527) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17595038527) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17595038527 : Int) * (880405334841154773233857392762012313324646179390292990787978882946369084589711325475212036469811487925078797994479865125121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (15490765785906453660219669206471377594995544985015558542732544533903787318117692759544592365180462202468956740223723560202267670536767 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G032082P00AtanDown) * q11EdgeS003G032082P00AtanP6) = N3.frac (15490765785906453660219669206471377594995544985015558542732544533903787318117692759544592365180462202468956740223723560202267670536767) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15490765785906453660219669206471377594995544985015558542732544533903787318117692759544592365180462202468956740223723560202267670536767 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (15490765785906453660219669206471377594995544985015558542732544533903787318117692759544592365180462202468956740223723560202267670536767 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G032082P00AtanDown) * q11EdgeS003G032082P00AtanP6) / (13 : Rat)) = N3.frac (15490765785906453660219669206471377594995544985015558542732544533903787318117692759544592365180462202468956740223723560202267670536767) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-13971751843171294864637726185498490738636261349106303095893168923652104052871038124163194500974119905865918357140460049081748855249 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (15490765785906453660219669206471377594995544985015558542732544533903787318117692759544592365180462202468956740223723560202267670536767 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-54895137532488706399673792922130130906370843652421248238998205111846273305534056255914049058738858046555244968212120946162463381806347573981311736492614533 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanH0) - (((-q11EdgeS003G032082P00AtanDown) * q11EdgeS003G032082P00AtanP6) / (13 : Rat))) = N3.frac (-54895137532488706399673792922130130906370843652421248238998205111846273305534056255914049058738858046555244968212120946162463381806347573981311736492614533) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-13971751843171294864637726185498490738636261349106303095893168923652104052871038124163194500974119905865918357140460049081748855249 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (15490765785906453660219669206471377594995544985015558542732544533903787318117692759544592365180462202468956740223723560202267670536767 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-54895137532488706389914610477009065100432452052344280354151011771286471423612553199554663048324711608042151778148429758607020635465401731053883104054451323 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanH0) + (((-q11EdgeS003G032082P00AtanDown) * q11EdgeS003G032082P00AtanP6) / (13 : Rat))) = N3.frac (-54895137532488706389914610477009065100432452052344280354151011771286471423612553199554663048324711608042151778148429758607020635465401731053883104054451323) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-35190077053 : Int) * 549755813888 - (-17595038527 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G032082P00AtanUp - q11EdgeS003G032082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-54895137532488706389914610477009065100432452052344280354151011771286471423612553199554663048324711608042151778148429758607020635465401731053883104054451323 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-54895137530928213187577697856463698809416458885591288484740238228468081805733415349155866635434983398564002410240777014107245230099574160203457624522071163 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanH0) + (((-q11EdgeS003G032082P00AtanDown) * q11EdgeS003G032082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P00AtanUp - q11EdgeS003G032082P00AtanDown)) = N3.frac (-54895137530928213187577697856463698809416458885591288484740238228468081805733415349155866635434983398564002410240777014107245230099574160203457624522071163) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G032082P00AtanSeries.lo = N3.frac (-54895137532488706399673792922130130906370843652421248238998205111846273305534056255914049058738858046555244968212120946162463381806347573981311736492614533) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_caed517d3248ef56
  have hBridge53 : q11EdgeS003G032082P00AtanSeries.hi = N3.frac (-54895137530928213187577697856463698809416458885591288484740238228468081805733415349155866635434983398564002410240777014107245230099574160203457624522071163) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0595fb2bb3da4c9a
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-54895137532488706399673792922130130906370843652421248238998205111846273305534056255914049058738858046555244968212120946162463381806347573981311736492614533 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-54895137532488706399673792922130130906370843652421248238998205111846273305534056255914049058738858046555244968212120946162463381806347573981311736492614533 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanH0) - (((-q11EdgeS003G032082P00AtanDown) * q11EdgeS003G032082P00AtanP6) / (13 : Rat))) = q11EdgeS003G032082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-54895137530928213187577697856463698809416458885591288484740238228468081805733415349155866635434983398564002410240777014107245230099574160203457624522071163 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-54895137530928213187577697856463698809416458885591288484740238228468081805733415349155866635434983398564002410240777014107245230099574160203457624522071163 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G032082P00AtanDown * q11EdgeS003G032082P00AtanH0) + (((-q11EdgeS003G032082P00AtanDown) * q11EdgeS003G032082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P00AtanUp - q11EdgeS003G032082P00AtanDown)) = q11EdgeS003G032082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3294510618b210ed : q11EdgeS003G032082P00AtanShifted.lo = N3.frac (34850545523822300632052653271341400635051111869597072558171337114414089240349179844102435735243572135314664903343176992270028228809295433566574652739245430420304967878027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f469cb4854faecf : q11EdgeS003G032082P00AtanShifted.hi = N3.frac (34850545523971120862110146090911571566116348131900259785182990735428308255462225051484706682199331477257115642360514388708592117398332106866195924478511439297645796014709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanShifted_exact : atanS q11EdgeS003G032082P00AtanReduced = q11EdgeS003G032082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082P00AtanReduced q11EdgeS003G032082P00AtanRatio q11EdgeS003G032082P00AtanIndex q11EdgeS003G032082P00AtanSeries q11EdgeS003G032082P00AtanShifted
    q11EdgeS003G032082P00AtanIndex_exact q11EdgeS003G032082P00AtanRatio_exact q11EdgeS003G032082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G032082P00AtanSeries.lo = N3.frac (-54895137532488706399673792922130130906370843652421248238998205111846273305534056255914049058738858046555244968212120946162463381806347573981311736492614533) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_caed517d3248ef56
  have hBridge9 : q11EdgeS003G032082P00AtanSeries.hi = N3.frac (-54895137530928213187577697856463698809416458885591288484740238228468081805733415349155866635434983398564002410240777014107245230099574160203457624522071163) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0595fb2bb3da4c9a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-54895137532488706399673792922130130906370843652421248238998205111846273305534056255914049058738858046555244968212120946162463381806347573981311736492614533 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (34850545523822300632052653271341400635051111869597072558171337114414089240349179844102435735243572135314664903343176992270028228809295433566574652739245430420304967878027 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G032082P00AtanSeries.lo) = N3.frac (34850545523822300632052653271341400635051111869597072558171337114414089240349179844102435735243572135314664903343176992270028228809295433566574652739245430420304967878027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-54895137530928213187577697856463698809416458885591288484740238228468081805733415349155866635434983398564002410240777014107245230099574160203457624522071163 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (34850545523971120862110146090911571566116348131900259785182990735428308255462225051484706682199331477257115642360514388708592117398332106866195924478511439297645796014709 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G032082P00AtanSeries.hi) = N3.frac (34850545523971120862110146090911571566116348131900259785182990735428308255462225051484706682199331477257115642360514388708592117398332106866195924478511439297645796014709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G032082P00AtanShifted.lo = N3.frac (34850545523822300632052653271341400635051111869597072558171337114414089240349179844102435735243572135314664903343176992270028228809295433566574652739245430420304967878027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3294510618b210ed
  have hBridge21 : q11EdgeS003G032082P00AtanShifted.hi = N3.frac (34850545523971120862110146090911571566116348131900259785182990735428308255462225051484706682199331477257115642360514388708592117398332106866195924478511439297645796014709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f469cb4854faecf
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (34850545523822300632052653271341400635051111869597072558171337114414089240349179844102435735243572135314664903343176992270028228809295433566574652739245430420304967878027 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (34850545523822300632052653271341400635051111869597072558171337114414089240349179844102435735243572135314664903343176992270028228809295433566574652739245430420304967878027 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G032082P00AtanSeries.lo) = q11EdgeS003G032082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (34850545523971120862110146090911571566116348131900259785182990735428308255462225051484706682199331477257115642360514388708592117398332106866195924478511439297645796014709 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (34850545523971120862110146090911571566116348131900259785182990735428308255462225051484706682199331477257115642360514388708592117398332106866195924478511439297645796014709 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G032082P00AtanSeries.hi) = q11EdgeS003G032082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G032082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3f70296752b2fee4 : q11EdgeS003G032082P00AtanPositive.lo = N3.frac (222178185149640572696716299086927100940646711326683797364672548223562915490372976171533381338262841723722518879100035753450379112401606807008801545099513065135558657688971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd2b49cf8b8ffa3f : q11EdgeS003G032082P00AtanPositive.hi = N3.frac (222178185149789392927591939766564087115712436590971177617094794445806770144703189234894269710528485239386099441608253125690510443098941728036861822304806947825972015151733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P00AtanPositive_exact : atanP q11EdgeS003G032082P00AtanMagnitude = q11EdgeS003G032082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082P00AtanMagnitude q11EdgeS003G032082P00AtanReduced q11EdgeS003G032082P00AtanShifted q11EdgeS003G032082P00AtanPositive
    q11EdgeS003G032082P00AtanReduced_exact q11EdgeS003G032082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P00AtanMagnitude = N3.frac (2675066841004089787431) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (1 : Int) * 578521766825000000000 < (2675066841004089787431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096545074179089787430 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082P00AtanShifted.lo = N3.frac (34850545523822300632052653271341400635051111869597072558171337114414089240349179844102435735243572135314664903343176992270028228809295433566574652739245430420304967878027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3294510618b210ed
  have hBridge24 : q11EdgeS003G032082P00AtanShifted.hi = N3.frac (34850545523971120862110146090911571566116348131900259785182990735428308255462225051484706682199331477257115642360514388708592117398332106866195924478511439297645796014709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f469cb4854faecf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (34850545523971120862110146090911571566116348131900259785182990735428308255462225051484706682199331477257115642360514388708592117398332106866195924478511439297645796014709 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (222178185149640572696716299086927100940646711326683797364672548223562915490372976171533381338262841723722518879100035753450379112401606807008801545099513065135558657688971 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P00AtanShifted.hi) = N3.frac (222178185149640572696716299086927100940646711326683797364672548223562915490372976171533381338262841723722518879100035753450379112401606807008801545099513065135558657688971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (34850545523822300632052653271341400635051111869597072558171337114414089240349179844102435735243572135314664903343176992270028228809295433566574652739245430420304967878027 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (222178185149789392927591939766564087115712436590971177617094794445806770144703189234894269710528485239386099441608253125690510443098941728036861822304806947825972015151733 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P00AtanShifted.lo) = N3.frac (222178185149789392927591939766564087115712436590971177617094794445806770144703189234894269710528485239386099441608253125690510443098941728036861822304806947825972015151733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082P00AtanPositive.lo = N3.frac (222178185149640572696716299086927100940646711326683797364672548223562915490372976171533381338262841723722518879100035753450379112401606807008801545099513065135558657688971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f70296752b2fee4
  have hBridge46 : q11EdgeS003G032082P00AtanPositive.hi = N3.frac (222178185149789392927591939766564087115712436590971177617094794445806770144703189234894269710528485239386099441608253125690510443098941728036861822304806947825972015151733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd2b49cf8b8ffa3f
  have hInt47 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (222178185149640572696716299086927100940646711326683797364672548223562915490372976171533381338262841723722518879100035753450379112401606807008801545099513065135558657688971 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (222178185149640572696716299086927100940646711326683797364672548223562915490372976171533381338262841723722518879100035753450379112401606807008801545099513065135558657688971 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P00AtanShifted.hi) = q11EdgeS003G032082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (222178185149789392927591939766564087115712436590971177617094794445806770144703189234894269710528485239386099441608253125690510443098941728036861822304806947825972015151733 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (222178185149789392927591939766564087115712436590971177617094794445806770144703189234894269710528485239386099441608253125690510443098941728036861822304806947825972015151733 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P00AtanShifted.lo) = q11EdgeS003G032082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082P00AtanValue_exact : atanI q11EdgeS003G032082P00AtanArgument = q11EdgeS003G032082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082P00AtanArgument q11EdgeS003G032082P00AtanMagnitude q11EdgeS003G032082P00AtanPositive q11EdgeS003G032082P00AtanValue
    q11EdgeS003G032082P00AtanMagnitude_exact q11EdgeS003G032082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P00AtanArgument = N3.frac (2675066841004089787431) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (0 : Int) * 578521766825000000000 ≤ (2675066841004089787431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2675066841004089787431 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P00AtanPositive.lo = N3.frac (222178185149640572696716299086927100940646711326683797364672548223562915490372976171533381338262841723722518879100035753450379112401606807008801545099513065135558657688971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f70296752b2fee4
  have hBridge10 : q11EdgeS003G032082P00AtanPositive.hi = N3.frac (222178185149789392927591939766564087115712436590971177617094794445806770144703189234894269710528485239386099441608253125690510443098941728036861822304806947825972015151733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd2b49cf8b8ffa3f
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1492930006504 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (222178185149640572696716299086927100940646711326683797364672548223562915490372976171533381338262841723722518879100035753450379112401606807008801545099513065135558657688971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41983407056121436849326810813636448092435893668731635588108758605693549929726055861155524162107614878901966497975415088143728453036775009640458787313213814730082532458496 rfl
  have hInt13 : (222178185149640572696716299086927100940646711326683797364672548223562915490372976171533381338262841723722518879100035753450379112401606807008801545099513065135558657688971 : Int) * 1099511627776 < ((1492930006504 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 121646164957241611950770989583202156989682626577195492255324812590029935132250778883070440536068380281411521923684234457544072640168799752974047077902786185269917467541503 rfl
  have hBridge14 : (rdn q11EdgeS003G032082P00AtanPositive.lo) = N3.frac (1492930006504) 1099511627776 := root129_rdn_cert (1492930006504 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1492930006506 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (222178185149789392927591939766564087115712436590971177617094794445806770144703189234894269710528485239386099441608253125690510443098941728036861822304806947825972015151733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41983409338834205543774616538121532132942635418266218438282477605336437180579020640158314451334436802512278404103880509499603564442167008864418003488794748904886457335807 rfl
  have hInt17 : (222178185149789392927591939766564087115712436590971177617094794445806770144703189234894269710528485239386099441608253125690510443098941728036861822304806947825972015151733 : Int) * 1099511627776 ≤ (1492930006506 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 121646162674528843256323183858717072949175884827660909405151093590387047881397814104067650246841558357801210017555769036188197528763407753750087861727205251095113542664192 rfl
  have hBridge18 : (rup q11EdgeS003G032082P00AtanPositive.hi) = N3.frac (1492930006506) 1099511627776 := root129_rup_cert (1492930006506 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082P00AtanValue.lo = N3.frac (186616250813) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G032082P00AtanValue.hi = N3.frac (746465003253) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1492930006504 : Int) * 137438953472 = (186616250813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082P00AtanPositive.lo) = q11EdgeS003G032082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1492930006506 : Int) * 549755813888 = (746465003253 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082P00AtanPositive.hi) = q11EdgeS003G032082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082P00 : EV := ⟨⟨((84319164843 : Rat) / 1099511627776), ((84319164847 : Rat) / 1099511627776)⟩, ⟨((817653835365 : Rat) / 1099511627776), ((408826917683 : Rat) / 549755813888)⟩, ⟨((186616250813 : Rat) / 137438953472), ((746465003253 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G032082P00AtU_exact : edge q11EdgeS003G032082P00U q11EdgeS003G032082Y = q11EdgeS003G032082P00 := by
  refine q11Edge082_exact q11EdgeS003G032082P00U q11EdgeS003G032082Y q11EdgeS003G032082P00LogArgument q11EdgeS003G032082P00AtanArgument q11EdgeS003G032082P00LogValue q11EdgeS003G032082P00AtanValue q11EdgeS003G032082P00
    q11EdgeS003G032082P00LogArgument_exact q11EdgeS003G032082P00AtanArgument_exact q11EdgeS003G032082P00LogValue_exact q11EdgeS003G032082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P00U = N3.frac (2675066841004089787431) (1301057368805372845000) := rfl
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
  have hInt18 : (0 : Int) * 1301057368805372845000 ≤ (2675066841004089787431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2675066841004089787431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082P00LogValue.lo = N3.frac (817653835365) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G032082P00LogValue.hi = N3.frac (408826917683) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (817653835365 : Int) * (1099511627776 : Int) = (817653835365 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.lo) = N3.frac (817653835365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (408826917683 : Int) * (549755813888 : Int) = (408826917683 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.hi) = N3.frac (408826917683) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082P00AtanValue.lo = N3.frac (186616250813) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G032082P00AtanValue.hi = N3.frac (746465003253) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((817653835365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281857792411 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.lo) - (1 : Rat)) = N3.frac (-281857792411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1430527705405155061340538142720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2675066841004089787431 : Int) * (-281857792411 : Int) * (1430527705405155061340538142720000 : Int) = (-753988434357280282107731914986141 : Int) * 1301057368805372845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.lo) - (1 : Rat))) = N3.frac (-753988434357280282107731914986141) (1430527705405155061340538142720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (558799884923888695836147712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (186616250813 : Int) * (558799884923888695836147712 : Int) = (337379884808106570871015625 : Int) * 260211473761074569 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082P00AtanValue.lo) = N3.frac (337379884808106570871015625) (558799884923888695836147712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1430527705405155061340538142720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (558799884923888695836147712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1430527705405155061340538142720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-753988434357280282107731914986141 : Int) * 558799884923888695836147712 + (337379884808106570871015625 : Int) * 1430527705405155061340538142720000) * (1430527705405155061340538142720000 : Int) = (109704070751472539322068085013859 : Int) * 1430527705405155061340538142720000 * 558799884923888695836147712 := rfl
  have hBridge57 : ((q11EdgeS003G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P00AtanValue.lo)) = N3.frac (109704070751472539322068085013859) (1430527705405155061340538142720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((408826917683 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140928896205 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.hi) - (1 : Rat)) = N3.frac (-140928896205) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (143052770540515506134053814272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2675066841004089787431 : Int) * (-140928896205 : Int) * (143052770540515506134053814272000 : Int) = (-75398843435460521526672782519871 : Int) * 1301057368805372845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.hi) - (1 : Rat))) = N3.frac (-75398843435460521526672782519871) (143052770540515506134053814272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (746465003253 : Int) * (2235199539695554783344590848 : Int) = (1349519539234234164005390625 : Int) * 260211473761074569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082P00AtanValue.hi) = N3.frac (1349519539234234164005390625) (2235199539695554783344590848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (143052770540515506134053814272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (143052770540515506134053814272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-75398843435460521526672782519871 : Int) * 2235199539695554783344590848 + (1349519539234234164005390625 : Int) * 143052770540515506134053814272000) * (143052770540515506134053814272000 : Int) = (10970407075530464969672217480129 : Int) * 143052770540515506134053814272000 * 2235199539695554783344590848 := rfl
  have hBridge77 : ((q11EdgeS003G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P00AtanValue.hi)) = N3.frac (10970407075530464969672217480129) (143052770540515506134053814272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1430527705405155061340538142720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (84319164843 : Int) * 1430527705405155061340538142720000 ≤ (109704070751472539322068085013859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1069231539822635457950520216387584 rfl
  have hInt80 : (109704070751472539322068085013859 : Int) * 1099511627776 < ((84319164843 : Int)+1) * 1430527705405155061340538142720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361296165582519603390017926332415 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P00AtanValue.lo))) = N3.frac (84319164843) 1099511627776 := root129_rdn_cert (84319164843 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (143052770540515506134053814272000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((84319164847 : Int)-1) * 143052770540515506134053814272000 < (10970407075530464969672217480129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99109833946038574904282242351103 rfl
  have hInt84 : (10970407075530464969672217480129 : Int) * 1099511627776 ≤ (84319164847 : Int) * 143052770540515506134053814272000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43942936594476931229771571920896 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P00AtanValue.hi))) = N3.frac (84319164847) 1099511627776 := root129_rup_cert (84319164847 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082P00.g.lo = N3.frac (84319164843) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (84319164843 : Int) * 1099511627776 = (84319164843 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P00AtanValue.lo))) = q11EdgeS003G032082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082P00.g.hi = N3.frac (84319164847) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (84319164847 : Int) * 1099511627776 = (84319164847 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P00AtanValue.hi))) = q11EdgeS003G032082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082P00.l.lo = N3.frac (817653835365) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817653835365 : Int) * 1099511627776 = (817653835365 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.lo) = q11EdgeS003G032082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082P00.l.hi = N3.frac (408826917683) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (408826917683 : Int) * 549755813888 = (408826917683 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P00LogValue.hi) = q11EdgeS003G032082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082P00.a.lo = N3.frac (186616250813) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (186616250813 : Int) * 137438953472 = (186616250813 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G032082P00AtanValue.lo = q11EdgeS003G032082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082P00.a.hi = N3.frac (746465003253) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (746465003253 : Int) * 549755813888 = (746465003253 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G032082P00AtanValue.hi = q11EdgeS003G032082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082P00_exact : edge (q11EdgeS003G032082X - pinnedEdge 0) q11EdgeS003G032082Y = q11EdgeS003G032082P00 := by
  rw [q11EdgeS003G032082P00U_exact]
  exact q11EdgeS003G032082P00AtU_exact

end Li2Lean.P0.Q11Data
end
