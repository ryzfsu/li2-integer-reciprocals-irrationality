/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G000.Coordinates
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
def q11EdgeS003G000082P00U : Rat := ((10764809872112266010799 : Rat) / 5042953842797936005000)
def q11EdgeS003G000082P00LogArgument : Rat := ((117007402817808981925793371272636721184618401 : Rat) / 25431383460590469848806464288075360025000000)
def q11EdgeS003G000082P00AtanArgument : Rat := ((10764809872112266010799 : Rat) / 1061259268550000000000)
theorem q11EdgeS003G000082P00U_exact : q11EdgeS003G000082X - pinnedEdge 0 = q11EdgeS003G000082P00U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 32 - (8 : Int) * 5042953842797936005000) * (5042953842797936005000 : Int) = (10764809872112266010799 : Int) * 5042953842797936005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G000082X - pinnedEdge 0) = N3.frac (10764809872112266010799) (5042953842797936005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082P00U = N3.frac (10764809872112266010799) (5042953842797936005000) := rfl
  have hInt9 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10764809872112266010799 : Int) * 5042953842797936005000 = (10764809872112266010799 : Int) * 5042953842797936005000 := rfl
  have hBridge12 : (q11EdgeS003G000082X - pinnedEdge 0) = q11EdgeS003G000082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082P00LogArgument_exact : q11EdgeS003G000082P00U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082P00LogArgument := by
  have hBridge1 : q11EdgeS003G000082P00U = N3.frac (10764809872112266010799) (5042953842797936005000) := rfl
  have hInt2 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10764809872112266010799 : Int) * (10764809872112266010799 : Int) * (25431383460590469848806464288075360025000000 : Int) = (115881131582725700906690871272636721184618401 : Int) * 5042953842797936005000 * 5042953842797936005000 := rfl
  have hBridge6 : (q11EdgeS003G000082P00U * q11EdgeS003G000082P00U) = N3.frac (115881131582725700906690871272636721184618401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00U ^ 2) = (q11EdgeS003G000082P00U * q11EdgeS003G000082P00U) := pow_two q11EdgeS003G000082P00U
  have hBridge8 : (q11EdgeS003G000082P00U ^ 2) = N3.frac (115881131582725700906690871272636721184618401) (25431383460590469848806464288075360025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt10 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (212251853710000000 : Int) * (212251853710000000 : Int) * (1017255338423618793952258571523014401 : Int) = (45050849403331240764100000000000000 : Int) * 1008590768559587201 * 1008590768559587201 := rfl
  have hBridge14 : (q11EdgeS003G000082Y * q11EdgeS003G000082Y) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G000082Y ^ 2) = (q11EdgeS003G000082Y * q11EdgeS003G000082Y) := pow_two q11EdgeS003G000082Y
  have hBridge16 : (q11EdgeS003G000082Y ^ 2) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := hBridge15.trans hBridge14
  have hInt17 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((115881131582725700906690871272636721184618401 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 25431383460590469848806464288075360025000000) * (25431383460590469848806464288075360025000000 : Int) = (117007402817808981925793371272636721184618401 : Int) * 25431383460590469848806464288075360025000000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082P00U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (117007402817808981925793371272636721184618401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082P00LogArgument = N3.frac (117007402817808981925793371272636721184618401) (25431383460590469848806464288075360025000000) := rfl
  have hInt23 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117007402817808981925793371272636721184618401 : Int) * 25431383460590469848806464288075360025000000 = (117007402817808981925793371272636721184618401 : Int) * 25431383460590469848806464288075360025000000 := rfl
  have hBridge26 : ((q11EdgeS003G000082P00U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082P00AtanArgument_exact : q11EdgeS003G000082P00U / q11EdgeS003G000082Y = q11EdgeS003G000082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G000082P00U = N3.frac (10764809872112266010799) (5042953842797936005000) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10764809872112266010799 : Int) * 1008590768559587201 * (1061259268550000000000 : Int) = (10764809872112266010799 : Int) * 5042953842797936005000 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082P00U / q11EdgeS003G000082Y) = N3.frac (10764809872112266010799) (1061259268550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082P00AtanArgument = N3.frac (10764809872112266010799) (1061259268550000000000) := rfl
  have hInt10 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10764809872112266010799 : Int) * 1061259268550000000000 = (10764809872112266010799 : Int) * 1061259268550000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082P00U / q11EdgeS003G000082Y) = q11EdgeS003G000082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082P00LogK : Int := 2
def q11EdgeS003G000082P00LogDown : Rat := ((632343695209 : Rat) / 549755813888)
def q11EdgeS003G000082P00LogUp : Rat := ((1264687390419 : Rat) / 1099511627776)
def q11EdgeS003G000082P00LogY : Rat := ((82587881321 : Rat) / 1182099509097)
theorem q11EdgeS003G000082P00LogK_exact : logRed q11EdgeS003G000082P00LogArgument = q11EdgeS003G000082P00LogK := by
  have hBridge1 : q11EdgeS003G000082P00LogArgument = N3.frac (117007402817808981925793371272636721184618401) (25431383460590469848806464288075360025000000) := rfl
  have hInt2 : (25431383460590469848806464288075360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6871830813883054829893657455040583604941601 : Int) * 117007402817808981925793371272636721184618401 + (-31616647099904885099969223600408886470215003 : Int) * 25431383460590469848806464288075360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082P00LogArgument.num = (117007402817808981925793371272636721184618401 : Int) ∧ q11EdgeS003G000082P00LogArgument.den = (25431383460590469848806464288075360025000000 : Nat) := N3.canonical hInt2 (6871830813883054829893657455040583604941601) (-31616647099904885099969223600408886470215003) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 117007402817808981925793371272636721184618401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (117007402817808981925793371272636721184618401 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 117007402817808981925793371272636721184618401 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25431383460590469848806464288075360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25431383460590469848806464288075360025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25431383460590469848806464288075360025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101725533842361879395225857152301440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117007402817808981925793371272636721184618401 : Int) * 1 * (101725533842361879395225857152301440100000000 : Int) = (117007402817808981925793371272636721184618401 : Int) * 25431383460590469848806464288075360025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082P00LogArgument / pow2z (2 : Int)) = N3.frac (117007402817808981925793371272636721184618401) (101725533842361879395225857152301440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101725533842361879395225857152301440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101725533842361879395225857152301440099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (117007402817808981925793371272636721184618401 : Int) * 3 ≤ (4 : Int) * 101725533842361879395225857152301440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55879926916020571803523314791295596846144797 rfl
  have hBridge42 : (q11EdgeS003G000082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101725533842361879395225857152301440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101725533842361879395225857152301440099999999 rfl
  have hInt45 : (2 : Int) * 101725533842361879395225857152301440100000000 ≤ (117007402817808981925793371272636721184618401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147571140768703186986928399513307283353855203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G000082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G000082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 117007402817808981925793371272636721184618401 : Int) - (Nat.log2 25431383460590469848806464288075360025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G000082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G000082P00LogDown_exact : rdn (q11EdgeS003G000082P00LogArgument / pow2z q11EdgeS003G000082P00LogK) = q11EdgeS003G000082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G000082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P00LogArgument = N3.frac (117007402817808981925793371272636721184618401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101725533842361879395225857152301440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117007402817808981925793371272636721184618401 : Int) * 1 * (101725533842361879395225857152301440100000000 : Int) = (117007402817808981925793371272636721184618401 : Int) * 25431383460590469848806464288075360025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P00LogArgument / pow2z q11EdgeS003G000082P00LogK) = N3.frac (117007402817808981925793371272636721184618401) (101725533842361879395225857152301440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101725533842361879395225857152301440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1264687390418 : Int) * 101725533842361879395225857152301440100000000 ≤ (117007402817808981925793371272636721184618401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76693045112199558546168934238900135112306176 rfl
  have hInt18 : (117007402817808981925793371272636721184618401 : Int) * 1099511627776 < ((1264687390418 : Int)+1) * 101725533842361879395225857152301440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25032488730162320849056922913401304987693823 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082P00LogArgument / pow2z q11EdgeS003G000082P00LogK)) = N3.frac (1264687390418) 1099511627776 := root129_rdn_cert (1264687390418 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P00LogDown = N3.frac (632343695209) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264687390418 : Int) * 549755813888 = (632343695209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082P00LogArgument / pow2z q11EdgeS003G000082P00LogK)) = q11EdgeS003G000082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P00LogUp_exact : rup (q11EdgeS003G000082P00LogArgument / pow2z q11EdgeS003G000082P00LogK) = q11EdgeS003G000082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G000082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P00LogArgument = N3.frac (117007402817808981925793371272636721184618401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101725533842361879395225857152301440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117007402817808981925793371272636721184618401 : Int) * 1 * (101725533842361879395225857152301440100000000 : Int) = (117007402817808981925793371272636721184618401 : Int) * 25431383460590469848806464288075360025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P00LogArgument / pow2z q11EdgeS003G000082P00LogK) = N3.frac (117007402817808981925793371272636721184618401) (101725533842361879395225857152301440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101725533842361879395225857152301440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1264687390419 : Int)-1) * 101725533842361879395225857152301440100000000 < (117007402817808981925793371272636721184618401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76693045112199558546168934238900135112306175 rfl
  have hInt18 : (117007402817808981925793371272636721184618401 : Int) * 1099511627776 ≤ (1264687390419 : Int) * 101725533842361879395225857152301440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25032488730162320849056922913401304987693824 rfl
  have hBridge19 : (rup (q11EdgeS003G000082P00LogArgument / pow2z q11EdgeS003G000082P00LogK)) = N3.frac (1264687390419) 1099511627776 := root129_rup_cert (1264687390419 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P00LogUp = N3.frac (1264687390419) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264687390419 : Int) * 1099511627776 = (1264687390419 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082P00LogArgument / pow2z q11EdgeS003G000082P00LogK)) = q11EdgeS003G000082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P00LogY_exact : logCoordinate q11EdgeS003G000082P00LogDown = q11EdgeS003G000082P00LogY := by
  have hBridge1 : q11EdgeS003G000082P00LogDown = N3.frac (632343695209) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((632343695209 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (82587881321 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082P00LogDown - (1 : Rat)) = N3.frac (82587881321) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((632343695209 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1182099509097 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082P00LogDown + (1 : Rat)) = N3.frac (1182099509097) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82587881321 : Int) * 549755813888 * (1182099509097 : Int) = (82587881321 : Int) * 549755813888 * (1182099509097 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082P00LogDown - (1 : Rat)) / (q11EdgeS003G000082P00LogDown + (1 : Rat))) = N3.frac (82587881321) (1182099509097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082P00LogDown = ((q11EdgeS003G000082P00LogDown - (1 : Rat)) / (q11EdgeS003G000082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082P00LogDown = N3.frac (82587881321) (1182099509097) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt23 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82587881321 : Int) * 1182099509097 = (82587881321 : Int) * 1182099509097 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082P00LogDown = q11EdgeS003G000082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082P00LogH0 : Rat := ((62258016656420036401823538094927807297196060693910869919326445785586331419283031270354255002643558526356779006953340358476 : Rat) / 62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905)
def q11EdgeS003G000082P00LogH1 : Rat := ((14870731468718835221123786968579418254812869806590169929695480909488750589968005625630733532996331 : Rat) / 44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545)
def q11EdgeS003G000082P00LogH2 : Rat := ((6388785640850847117326594964758092175889815928983352048057334056628103776 : Rat) / 31832519332452907696734599804621225079228980979876950420402788178881967505)
def q11EdgeS003G000082P00LogH3 : Rat := ((653351838589006080096571182514643617025829452855 : Rat) / 4556096701110089250119643887660182666605669766989)
def q11EdgeS003G000082P00LogH4 : Rat := ((51960735914986116059444 : Rat) / 465786416469122795251803)
def q11EdgeS003G000082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P00LogP1 : Rat := ((6820758141091580705041 : Rat) / 1397359249407368385755409)
def q11EdgeS003G000082P00LogP2 : Rat := ((46522741619267075559942228003097806642811681 : Rat) / 1952612871904323964336990237568649714259572757281)
def q11EdgeS003G000082P00LogP3 : Rat := ((317320368645516013556670837911265266975953722975074408000570383921 : Rat) / 2728501657067392088291537126110390721076769798275167178891667558189882929)
def q11EdgeS003G000082P00LogP4 : Rat := ((2164365487773084915696955369265329634681452712167530444394092093126784177750629230045761 : Rat) / 3812697027526451866454106071029956347355756485325622422403521467285229075641442151590460938512961)
def q11EdgeS003G000082P00LogP5 : Rat := ((14762613521025919016760974005433247515416503918364611439292755533903686325486229713906632233659274773073381201 : Rat) / 5327707456602067341220854842865134802804221435014973102907385188638719236857525649202955391769863787944696731239122356049)
def q11EdgeS003G000082P00LogP6 : Rat := ((100692216357326182360082482039838140718436592679067927826468959813510814336669131077201702245960965731000605452203912873817335334241 : Rat) / 7444721292619504498148840388902732430151973431881782892249829637502970170699925503119948153631228711865783710403549465774916983250690290725619041)
theorem q11EdgeS003G000082P00LogH6_exact : hsum (q11EdgeS003G000082P00LogY ^ 2) 6 0 = q11EdgeS003G000082P00LogH6 := by
  have hBridge1 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt2 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge6 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge8 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082P00LogH5_exact : hsum (q11EdgeS003G000082P00LogY ^ 2) 5 1 = q11EdgeS003G000082P00LogH5 := by
  have hBridge1 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt2 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge6 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge8 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6820758141091580705041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1397359249407368385755409 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH6)) = q11EdgeS003G000082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P00LogY ^ 2) 5 0 q11EdgeS003G000082P00LogH6 q11EdgeS003G000082P00LogH5 q11EdgeS003G000082P00LogH6_exact hBridge32
theorem q11EdgeS003G000082P00LogH4_exact : hsum (q11EdgeS003G000082P00LogY ^ 2) 4 2 = q11EdgeS003G000082P00LogH4 := by
  have hBridge1 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt2 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge6 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge8 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P00LogH4 = N3.frac (51960735914986116059444) (465786416469122795251803) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6820758141091580705041 : Int) * (1 : Int) * (1397359249407368385755409 : Int) = (620068921917416427731 : Int) * 1397359249407368385755409 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH5) = N3.frac (620068921917416427731) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (465786416469122795251803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1397359249407368385755409 + (620068921917416427731 : Int) * 9) * (465786416469122795251803 : Int) = (51960735914986116059444 : Int) * 9 * 1397359249407368385755409 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH5)) = N3.frac (51960735914986116059444) (465786416469122795251803) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (465786416469122795251803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (465786416469122795251803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51960735914986116059444 : Int) * 465786416469122795251803 = (51960735914986116059444 : Int) * 465786416469122795251803 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH5)) = q11EdgeS003G000082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P00LogY ^ 2) 4 1 q11EdgeS003G000082P00LogH5 q11EdgeS003G000082P00LogH4 q11EdgeS003G000082P00LogH5_exact hBridge32
theorem q11EdgeS003G000082P00LogH3_exact : hsum (q11EdgeS003G000082P00LogY ^ 2) 3 3 = q11EdgeS003G000082P00LogH3 := by
  have hBridge1 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt2 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge6 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge8 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P00LogH3 = N3.frac (653351838589006080096571182514643617025829452855) (4556096701110089250119643887660182666605669766989) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P00LogH4 = N3.frac (51960735914986116059444) (465786416469122795251803) := rfl
  have hInt19 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (465786416469122795251803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (650870957301441321445663412522883238086524252427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6820758141091580705041 : Int) * (51960735914986116059444 : Int) * (650870957301441321445663412522883238086524252427 : Int) = (354411612509251235843967141680054134186457204 : Int) * 1397359249407368385755409 * 465786416469122795251803 := rfl
  have hBridge23 : ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH4) = N3.frac (354411612509251235843967141680054134186457204) (650870957301441321445663412522883238086524252427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (650870957301441321445663412522883238086524252427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4556096701110089250119643887660182666605669766989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 650870957301441321445663412522883238086524252427 + (354411612509251235843967141680054134186457204 : Int) * 7) * (4556096701110089250119643887660182666605669766989 : Int) = (653351838589006080096571182514643617025829452855 : Int) * 7 * 650870957301441321445663412522883238086524252427 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH4)) = N3.frac (653351838589006080096571182514643617025829452855) (4556096701110089250119643887660182666605669766989) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4556096701110089250119643887660182666605669766989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4556096701110089250119643887660182666605669766989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (653351838589006080096571182514643617025829452855 : Int) * 4556096701110089250119643887660182666605669766989 = (653351838589006080096571182514643617025829452855 : Int) * 4556096701110089250119643887660182666605669766989 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH4)) = q11EdgeS003G000082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P00LogY ^ 2) 3 2 q11EdgeS003G000082P00LogH4 q11EdgeS003G000082P00LogH3 q11EdgeS003G000082P00LogH4_exact hBridge32
theorem q11EdgeS003G000082P00LogH2_exact : hsum (q11EdgeS003G000082P00LogY ^ 2) 2 4 = q11EdgeS003G000082P00LogH2 := by
  have hBridge1 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt2 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge6 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge8 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P00LogH2 = N3.frac (6388785640850847117326594964758092175889815928983352048057334056628103776) (31832519332452907696734599804621225079228980979876950420402788178881967505) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P00LogH3 = N3.frac (653351838589006080096571182514643617025829452855) (4556096701110089250119643887660182666605669766989) := rfl
  have hInt19 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4556096701110089250119643887660182666605669766989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6366503866490581539346919960924245015845796195975390084080557635776393501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6820758141091580705041 : Int) * (653351838589006080096571182514643617025829452855 : Int) * (6366503866490581539346919960924245015845796195975390084080557635776393501 : Int) = (4456354872053115595935000766769432008803946601592392795355284170342055 : Int) * 1397359249407368385755409 * 4556096701110089250119643887660182666605669766989 := rfl
  have hBridge23 : ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH3) = N3.frac (4456354872053115595935000766769432008803946601592392795355284170342055) (6366503866490581539346919960924245015845796195975390084080557635776393501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6366503866490581539346919960924245015845796195975390084080557635776393501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31832519332452907696734599804621225079228980979876950420402788178881967505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6366503866490581539346919960924245015845796195975390084080557635776393501 + (4456354872053115595935000766769432008803946601592392795355284170342055 : Int) * 5) * (31832519332452907696734599804621225079228980979876950420402788178881967505 : Int) = (6388785640850847117326594964758092175889815928983352048057334056628103776 : Int) * 5 * 6366503866490581539346919960924245015845796195975390084080557635776393501 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH3)) = N3.frac (6388785640850847117326594964758092175889815928983352048057334056628103776) (31832519332452907696734599804621225079228980979876950420402788178881967505) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31832519332452907696734599804621225079228980979876950420402788178881967505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31832519332452907696734599804621225079228980979876950420402788178881967505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6388785640850847117326594964758092175889815928983352048057334056628103776 : Int) * 31832519332452907696734599804621225079228980979876950420402788178881967505 = (6388785640850847117326594964758092175889815928983352048057334056628103776 : Int) * 31832519332452907696734599804621225079228980979876950420402788178881967505 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH3)) = q11EdgeS003G000082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P00LogY ^ 2) 2 3 q11EdgeS003G000082P00LogH3 q11EdgeS003G000082P00LogH2 q11EdgeS003G000082P00LogH3_exact hBridge32
theorem q11EdgeS003G000082P00LogH1_exact : hsum (q11EdgeS003G000082P00LogY ^ 2) 1 5 = q11EdgeS003G000082P00LogH1 := by
  have hBridge1 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt2 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge6 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge8 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P00LogH1 = N3.frac (14870731468718835221123786968579418254812869806590169929695480909488750589968005625630733532996331) (44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P00LogH2 = N3.frac (6388785640850847117326594964758092175889815928983352048057334056628103776) (31832519332452907696734599804621225079228980979876950420402788178881967505) := rfl
  have hInt19 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31832519332452907696734599804621225079228980979876950420402788178881967505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6820758141091580705041 : Int) * (6388785640850847117326594964758092175889815928983352048057334056628103776 : Int) * (44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545 : Int) = (43576361671522407135596692351810237318261252546082731459564092268415295806841702778940994334816 : Int) * 1397359249407368385755409 * 31832519332452907696734599804621225079228980979876950420402788178881967505 := rfl
  have hBridge23 : ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH2) = N3.frac (43576361671522407135596692351810237318261252546082731459564092268415295806841702778940994334816) (44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545 + (43576361671522407135596692351810237318261252546082731459564092268415295806841702778940994334816 : Int) * 3) * (44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545 : Int) = (14870731468718835221123786968579418254812869806590169929695480909488750589968005625630733532996331 : Int) * 3 * 44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH2)) = N3.frac (14870731468718835221123786968579418254812869806590169929695480909488750589968005625630733532996331) (44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14870731468718835221123786968579418254812869806590169929695480909488750589968005625630733532996331 : Int) * 44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545 = (14870731468718835221123786968579418254812869806590169929695480909488750589968005625630733532996331 : Int) * 44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH2)) = q11EdgeS003G000082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P00LogY ^ 2) 1 4 q11EdgeS003G000082P00LogH2 q11EdgeS003G000082P00LogH1 q11EdgeS003G000082P00LogH2_exact hBridge32
theorem q11EdgeS003G000082P00LogH0_exact : hsum (q11EdgeS003G000082P00LogY ^ 2) 0 6 = q11EdgeS003G000082P00LogH0 := by
  have hBridge1 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt2 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge6 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge8 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P00LogH0 = N3.frac (62258016656420036401823538094927807297196060693910869919326445785586331419283031270354255002643558526356779006953340358476) (62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P00LogH1 = N3.frac (14870731468718835221123786968579418254812869806590169929695480909488750589968005625630733532996331) (44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545) := rfl
  have hInt19 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6820758141091580705041 : Int) * (14870731468718835221123786968579418254812869806590169929695480909488750589968005625630733532996331 : Int) * (62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905 : Int) = (101429662729250754246898261501234597813477285402850385406951918134606989278565362986442098661814333668650475830246204571 : Int) * 1397359249407368385755409 * 44481465321141938441964570828682824052483825662132261594707750451661005882483491768555377615984545 := rfl
  have hBridge23 : ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH1) = N3.frac (101429662729250754246898261501234597813477285402850385406951918134606989278565362986442098661814333668650475830246204571) (62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905 + (101429662729250754246898261501234597813477285402850385406951918134606989278565362986442098661814333668650475830246204571 : Int) * 1) * (62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905 : Int) = (62258016656420036401823538094927807297196060693910869919326445785586331419283031270354255002643558526356779006953340358476 : Int) * 1 * 62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH1)) = N3.frac (62258016656420036401823538094927807297196060693910869919326445785586331419283031270354255002643558526356779006953340358476) (62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62258016656420036401823538094927807297196060693910869919326445785586331419283031270354255002643558526356779006953340358476 : Int) * 62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905 = (62258016656420036401823538094927807297196060693910869919326445785586331419283031270354255002643558526356779006953340358476 : Int) * 62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P00LogY ^ 2) * q11EdgeS003G000082P00LogH1)) = q11EdgeS003G000082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P00LogY ^ 2) 0 5 q11EdgeS003G000082P00LogH1 q11EdgeS003G000082P00LogH0 q11EdgeS003G000082P00LogH1_exact hBridge32
theorem q11EdgeS003G000082P00LogP0_exact : (q11EdgeS003G000082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P00LogP0 := by
  have hBridge1 : q11EdgeS003G000082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082P00LogP1_exact : (q11EdgeS003G000082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P00LogP1 := by
  have hBridge1 : q11EdgeS003G000082P00LogP1 = N3.frac (6820758141091580705041) (1397359249407368385755409) := rfl
  have hBridge2 : q11EdgeS003G000082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt4 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge8 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge10 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6820758141091580705041 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1 * 1397359249407368385755409 := rfl
  have hBridge15 : (q11EdgeS003G000082P00LogP0 * (q11EdgeS003G000082P00LogY ^ 2)) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6820758141091580705041 : Int) * 1397359249407368385755409 = (6820758141091580705041 : Int) * 1397359249407368385755409 := rfl
  have hBridge19 : (q11EdgeS003G000082P00LogP0 * (q11EdgeS003G000082P00LogY ^ 2)) = q11EdgeS003G000082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P00LogY ^ 2) 0 q11EdgeS003G000082P00LogP0 q11EdgeS003G000082P00LogP1 q11EdgeS003G000082P00LogP0_exact hBridge19
theorem q11EdgeS003G000082P00LogP2_exact : (q11EdgeS003G000082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P00LogP2 := by
  have hBridge1 : q11EdgeS003G000082P00LogP2 = N3.frac (46522741619267075559942228003097806642811681) (1952612871904323964336990237568649714259572757281) := rfl
  have hBridge2 : q11EdgeS003G000082P00LogP1 = N3.frac (6820758141091580705041) (1397359249407368385755409) := rfl
  have hBridge3 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt4 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge8 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge10 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge9.trans hBridge8
  have hInt11 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1952612871904323964336990237568649714259572757281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6820758141091580705041 : Int) * (6820758141091580705041 : Int) * (1952612871904323964336990237568649714259572757281 : Int) = (46522741619267075559942228003097806642811681 : Int) * 1397359249407368385755409 * 1397359249407368385755409 := rfl
  have hBridge15 : (q11EdgeS003G000082P00LogP1 * (q11EdgeS003G000082P00LogY ^ 2)) = N3.frac (46522741619267075559942228003097806642811681) (1952612871904323964336990237568649714259572757281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1952612871904323964336990237568649714259572757281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1952612871904323964336990237568649714259572757281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46522741619267075559942228003097806642811681 : Int) * 1952612871904323964336990237568649714259572757281 = (46522741619267075559942228003097806642811681 : Int) * 1952612871904323964336990237568649714259572757281 := rfl
  have hBridge19 : (q11EdgeS003G000082P00LogP1 * (q11EdgeS003G000082P00LogY ^ 2)) = q11EdgeS003G000082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P00LogY ^ 2) 1 q11EdgeS003G000082P00LogP1 q11EdgeS003G000082P00LogP2 q11EdgeS003G000082P00LogP1_exact hBridge19
theorem q11EdgeS003G000082P00LogP3_exact : (q11EdgeS003G000082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P00LogP3 := by
  have hBridge1 : q11EdgeS003G000082P00LogP3 = N3.frac (317320368645516013556670837911265266975953722975074408000570383921) (2728501657067392088291537126110390721076769798275167178891667558189882929) := rfl
  have hBridge2 : q11EdgeS003G000082P00LogP2 = N3.frac (46522741619267075559942228003097806642811681) (1952612871904323964336990237568649714259572757281) := rfl
  have hBridge3 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt4 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge8 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge10 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge9.trans hBridge8
  have hInt11 : (1952612871904323964336990237568649714259572757281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2728501657067392088291537126110390721076769798275167178891667558189882929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46522741619267075559942228003097806642811681 : Int) * (6820758141091580705041 : Int) * (2728501657067392088291537126110390721076769798275167178891667558189882929 : Int) = (317320368645516013556670837911265266975953722975074408000570383921 : Int) * 1952612871904323964336990237568649714259572757281 * 1397359249407368385755409 := rfl
  have hBridge15 : (q11EdgeS003G000082P00LogP2 * (q11EdgeS003G000082P00LogY ^ 2)) = N3.frac (317320368645516013556670837911265266975953722975074408000570383921) (2728501657067392088291537126110390721076769798275167178891667558189882929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2728501657067392088291537126110390721076769798275167178891667558189882929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2728501657067392088291537126110390721076769798275167178891667558189882929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (317320368645516013556670837911265266975953722975074408000570383921 : Int) * 2728501657067392088291537126110390721076769798275167178891667558189882929 = (317320368645516013556670837911265266975953722975074408000570383921 : Int) * 2728501657067392088291537126110390721076769798275167178891667558189882929 := rfl
  have hBridge19 : (q11EdgeS003G000082P00LogP2 * (q11EdgeS003G000082P00LogY ^ 2)) = q11EdgeS003G000082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P00LogY ^ 2) 2 q11EdgeS003G000082P00LogP2 q11EdgeS003G000082P00LogP3 q11EdgeS003G000082P00LogP2_exact hBridge19
theorem q11EdgeS003G000082P00LogP4_exact : (q11EdgeS003G000082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P00LogP4 := by
  have hBridge1 : q11EdgeS003G000082P00LogP4 = N3.frac (2164365487773084915696955369265329634681452712167530444394092093126784177750629230045761) (3812697027526451866454106071029956347355756485325622422403521467285229075641442151590460938512961) := rfl
  have hBridge2 : q11EdgeS003G000082P00LogP3 = N3.frac (317320368645516013556670837911265266975953722975074408000570383921) (2728501657067392088291537126110390721076769798275167178891667558189882929) := rfl
  have hBridge3 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt4 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge8 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge10 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge9.trans hBridge8
  have hInt11 : (2728501657067392088291537126110390721076769798275167178891667558189882929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3812697027526451866454106071029956347355756485325622422403521467285229075641442151590460938512961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317320368645516013556670837911265266975953722975074408000570383921 : Int) * (6820758141091580705041 : Int) * (3812697027526451866454106071029956347355756485325622422403521467285229075641442151590460938512961 : Int) = (2164365487773084915696955369265329634681452712167530444394092093126784177750629230045761 : Int) * 2728501657067392088291537126110390721076769798275167178891667558189882929 * 1397359249407368385755409 := rfl
  have hBridge15 : (q11EdgeS003G000082P00LogP3 * (q11EdgeS003G000082P00LogY ^ 2)) = N3.frac (2164365487773084915696955369265329634681452712167530444394092093126784177750629230045761) (3812697027526451866454106071029956347355756485325622422403521467285229075641442151590460938512961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3812697027526451866454106071029956347355756485325622422403521467285229075641442151590460938512961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3812697027526451866454106071029956347355756485325622422403521467285229075641442151590460938512961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2164365487773084915696955369265329634681452712167530444394092093126784177750629230045761 : Int) * 3812697027526451866454106071029956347355756485325622422403521467285229075641442151590460938512961 = (2164365487773084915696955369265329634681452712167530444394092093126784177750629230045761 : Int) * 3812697027526451866454106071029956347355756485325622422403521467285229075641442151590460938512961 := rfl
  have hBridge19 : (q11EdgeS003G000082P00LogP3 * (q11EdgeS003G000082P00LogY ^ 2)) = q11EdgeS003G000082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P00LogY ^ 2) 3 q11EdgeS003G000082P00LogP3 q11EdgeS003G000082P00LogP4 q11EdgeS003G000082P00LogP3_exact hBridge19
theorem q11EdgeS003G000082P00LogP5_exact : (q11EdgeS003G000082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P00LogP5 := by
  have hBridge1 : q11EdgeS003G000082P00LogP5 = N3.frac (14762613521025919016760974005433247515416503918364611439292755533903686325486229713906632233659274773073381201) (5327707456602067341220854842865134802804221435014973102907385188638719236857525649202955391769863787944696731239122356049) := rfl
  have hBridge2 : q11EdgeS003G000082P00LogP4 = N3.frac (2164365487773084915696955369265329634681452712167530444394092093126784177750629230045761) (3812697027526451866454106071029956347355756485325622422403521467285229075641442151590460938512961) := rfl
  have hBridge3 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt4 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge8 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge10 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge9.trans hBridge8
  have hInt11 : (3812697027526451866454106071029956347355756485325622422403521467285229075641442151590460938512961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5327707456602067341220854842865134802804221435014973102907385188638719236857525649202955391769863787944696731239122356049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2164365487773084915696955369265329634681452712167530444394092093126784177750629230045761 : Int) * (6820758141091580705041 : Int) * (5327707456602067341220854842865134802804221435014973102907385188638719236857525649202955391769863787944696731239122356049 : Int) = (14762613521025919016760974005433247515416503918364611439292755533903686325486229713906632233659274773073381201 : Int) * 3812697027526451866454106071029956347355756485325622422403521467285229075641442151590460938512961 * 1397359249407368385755409 := rfl
  have hBridge15 : (q11EdgeS003G000082P00LogP4 * (q11EdgeS003G000082P00LogY ^ 2)) = N3.frac (14762613521025919016760974005433247515416503918364611439292755533903686325486229713906632233659274773073381201) (5327707456602067341220854842865134802804221435014973102907385188638719236857525649202955391769863787944696731239122356049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5327707456602067341220854842865134802804221435014973102907385188638719236857525649202955391769863787944696731239122356049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5327707456602067341220854842865134802804221435014973102907385188638719236857525649202955391769863787944696731239122356049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14762613521025919016760974005433247515416503918364611439292755533903686325486229713906632233659274773073381201 : Int) * 5327707456602067341220854842865134802804221435014973102907385188638719236857525649202955391769863787944696731239122356049 = (14762613521025919016760974005433247515416503918364611439292755533903686325486229713906632233659274773073381201 : Int) * 5327707456602067341220854842865134802804221435014973102907385188638719236857525649202955391769863787944696731239122356049 := rfl
  have hBridge19 : (q11EdgeS003G000082P00LogP4 * (q11EdgeS003G000082P00LogY ^ 2)) = q11EdgeS003G000082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P00LogY ^ 2) 4 q11EdgeS003G000082P00LogP4 q11EdgeS003G000082P00LogP5 q11EdgeS003G000082P00LogP4_exact hBridge19
theorem q11EdgeS003G000082P00LogP6_exact : (q11EdgeS003G000082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P00LogP6 := by
  have hBridge1 : q11EdgeS003G000082P00LogP6 = N3.frac (100692216357326182360082482039838140718436592679067927826468959813510814336669131077201702245960965731000605452203912873817335334241) (7444721292619504498148840388902732430151973431881782892249829637502970170699925503119948153631228711865783710403549465774916983250690290725619041) := rfl
  have hBridge2 : q11EdgeS003G000082P00LogP5 = N3.frac (14762613521025919016760974005433247515416503918364611439292755533903686325486229713906632233659274773073381201) (5327707456602067341220854842865134802804221435014973102907385188638719236857525649202955391769863787944696731239122356049) := rfl
  have hBridge3 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hInt4 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge8 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge10 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge9.trans hBridge8
  have hInt11 : (5327707456602067341220854842865134802804221435014973102907385188638719236857525649202955391769863787944696731239122356049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7444721292619504498148840388902732430151973431881782892249829637502970170699925503119948153631228711865783710403549465774916983250690290725619041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14762613521025919016760974005433247515416503918364611439292755533903686325486229713906632233659274773073381201 : Int) * (6820758141091580705041 : Int) * (7444721292619504498148840388902732430151973431881782892249829637502970170699925503119948153631228711865783710403549465774916983250690290725619041 : Int) = (100692216357326182360082482039838140718436592679067927826468959813510814336669131077201702245960965731000605452203912873817335334241 : Int) * 5327707456602067341220854842865134802804221435014973102907385188638719236857525649202955391769863787944696731239122356049 * 1397359249407368385755409 := rfl
  have hBridge15 : (q11EdgeS003G000082P00LogP5 * (q11EdgeS003G000082P00LogY ^ 2)) = N3.frac (100692216357326182360082482039838140718436592679067927826468959813510814336669131077201702245960965731000605452203912873817335334241) (7444721292619504498148840388902732430151973431881782892249829637502970170699925503119948153631228711865783710403549465774916983250690290725619041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7444721292619504498148840388902732430151973431881782892249829637502970170699925503119948153631228711865783710403549465774916983250690290725619041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7444721292619504498148840388902732430151973431881782892249829637502970170699925503119948153631228711865783710403549465774916983250690290725619041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100692216357326182360082482039838140718436592679067927826468959813510814336669131077201702245960965731000605452203912873817335334241 : Int) * 7444721292619504498148840388902732430151973431881782892249829637502970170699925503119948153631228711865783710403549465774916983250690290725619041 = (100692216357326182360082482039838140718436592679067927826468959813510814336669131077201702245960965731000605452203912873817335334241 : Int) * 7444721292619504498148840388902732430151973431881782892249829637502970170699925503119948153631228711865783710403549465774916983250690290725619041 := rfl
  have hBridge19 : (q11EdgeS003G000082P00LogP5 * (q11EdgeS003G000082P00LogY ^ 2)) = q11EdgeS003G000082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P00LogY ^ 2) 5 q11EdgeS003G000082P00LogP5 q11EdgeS003G000082P00LogP6 q11EdgeS003G000082P00LogP5_exact hBridge19
def q11EdgeS003G000082P00LogPositive : QI := ⟨((839066583409 : Rat) / 549755813888), ((419533291705 : Rat) / 274877906944)⟩
theorem q11EdgeS003G000082P00LogPositive_exact : logPos q11EdgeS003G000082P00LogArgument q11EdgeS003G000082P00LogK = q11EdgeS003G000082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082P00LogArgument q11EdgeS003G000082P00LogK q11EdgeS003G000082P00LogDown q11EdgeS003G000082P00LogUp q11EdgeS003G000082P00LogY q11EdgeS003G000082P00LogH0 q11EdgeS003G000082P00LogP6 q11EdgeS003G000082P00LogPositive
    q11EdgeS003G000082P00LogDown_exact q11EdgeS003G000082P00LogUp_exact q11EdgeS003G000082P00LogY_exact q11EdgeS003G000082P00LogH0_exact q11EdgeS003G000082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P00LogDown = N3.frac (632343695209) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G000082P00LogUp = N3.frac (1264687390419) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G000082P00LogY = N3.frac (82587881321) (1182099509097) := rfl
  have hBridge7 : q11EdgeS003G000082P00LogH0 = N3.frac (62258016656420036401823538094927807297196060693910869919326445785586331419283031270354255002643558526356779006953340358476) (62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905) := rfl
  have hBridge8 : q11EdgeS003G000082P00LogP6 = N3.frac (100692216357326182360082482039838140718436592679067927826468959813510814336669131077201702245960965731000605452203912873817335334241) (7444721292619504498148840388902732430151973431881782892249829637502970170699925503119948153631228711865783710403549465774916983250690290725619041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (632343695209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632343695208 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1182099509097 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1182099509096 rfl
  have hInt15 : (0 : Int) * 1182099509097 ≤ (82587881321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82587881321 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G000082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82587881321 : Int) * (62258016656420036401823538094927807297196060693910869919326445785586331419283031270354255002643558526356779006953340358476 : Int) * (73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785 : Int) = (5141757690901259199080302232168220181123586036657423832249201348796744551655520477465149077785696752839871315130086707310335484426796 : Int) * 1182099509097 * 62156586993690785647576639833426572699382583408508019533919493867451724430004465907367812903981744192688128531123094153905 := rfl
  have hBridge21 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogH0) = N3.frac (5141757690901259199080302232168220181123586036657423832249201348796744551655520477465149077785696752839871315130086707310335484426796) (73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5141757690901259199080302232168220181123586036657423832249201348796744551655520477465149077785696752839871315130086707310335484426796 : Int) * (73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785 : Int) = (10283515381802518398160604464336440362247172073314847664498402697593489103311040954930298155571393505679742630260173414620670968853592 : Int) * 1 * 73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogH0)) = N3.frac (10283515381802518398160604464336440362247172073314847664498402697593489103311040954930298155571393505679742630260173414620670968853592) (73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7444721292619504498148840388902732430151973431881782892249829637502970170699925503119948153631228711865783710403549465774916983250690290725619041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8800401385369499556469127568961726572164589634933241925865656460374142499663816230132561454315566998265474583019215035258885968596569163953138480287535915977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82587881321 : Int) * (100692216357326182360082482039838140718436592679067927826468959813510814336669131077201702245960965731000605452203912873817335334241 : Int) * (8800401385369499556469127568961726572164589634933241925865656460374142499663816230132561454315566998265474583019215035258885968596569163953138480287535915977 : Int) = (8315956814467309677640495714477266359703538992842479464229811935568549426786895535848127073868603389390426013665762294314650138816755575612361 : Int) * 1182099509097 * 7444721292619504498148840388902732430151973431881782892249829637502970170699925503119948153631228711865783710403549465774916983250690290725619041 := rfl
  have hBridge31 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogP6) = N3.frac (8315956814467309677640495714477266359703538992842479464229811935568549426786895535848127073868603389390426013665762294314650138816755575612361) (8800401385369499556469127568961726572164589634933241925865656460374142499663816230132561454315566998265474583019215035258885968596569163953138480287535915977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1182099509097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (82587881321 : Int) * (82587881321 : Int) * (1397359249407368385755409 : Int) = (6820758141091580705041 : Int) * 1182099509097 * 1182099509097 := rfl
  have hBridge36 : (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) = N3.frac (6820758141091580705041) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G000082P00LogY ^ 2) = (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogY) := pow_two q11EdgeS003G000082P00LogY
  have hBridge38 : (q11EdgeS003G000082P00LogY ^ 2) = N3.frac (6820758141091580705041) (1397359249407368385755409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1397359249407368385755409 - (6820758141091580705041 : Int) * 1) * (1397359249407368385755409 : Int) = (1390538491266276805050368 : Int) * 1 * 1397359249407368385755409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G000082P00LogY ^ 2)) = N3.frac (1390538491266276805050368) (1397359249407368385755409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8800401385369499556469127568961726572164589634933241925865656460374142499663816230132561454315566998265474583019215035258885968596569163953138480287535915977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1397359249407368385755409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8757445066570600911107746665956925042912951711121500291840633067127753354017452046693275487424272667597634967516043766768886432635099665319911973712092463104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1390538491266276805050368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8315956814467309677640495714477266359703538992842479464229811935568549426786895535848127073868603389390426013665762294314650138816755575612361 : Int) * 1397359249407368385755409 * (8757445066570600911107746665956925042912951711121500291840633067127753354017452046693275487424272667597634967516043766768886432635099665319911973712092463104 : Int) = (8315956814467309677640495714477266359703538992842479464229811935568549426786895535848127073868603389390426013665762294314650138816755575612361 : Int) * 8800401385369499556469127568961726572164589634933241925865656460374142499663816230132561454315566998265474583019215035258885968596569163953138480287535915977 * (1390538491266276805050368 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogP6) / ((1 : Rat) - (q11EdgeS003G000082P00LogY ^ 2))) = N3.frac (8315956814467309677640495714477266359703538992842479464229811935568549426786895535848127073868603389390426013665762294314650138816755575612361) (8757445066570600911107746665956925042912951711121500291840633067127753354017452046693275487424272667597634967516043766768886432635099665319911973712092463104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8757445066570600911107746665956925042912951711121500291840633067127753354017452046693275487424272667597634967516043766768886432635099665319911973712092463104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4378722533285300455553873332978462521456475855560750145920316533563876677008726023346637743712136333798817483758021883384443216317549832659955986856046231552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8315956814467309677640495714477266359703538992842479464229811935568549426786895535848127073868603389390426013665762294314650138816755575612361 : Int) * (4378722533285300455553873332978462521456475855560750145920316533563876677008726023346637743712136333798817483758021883384443216317549832659955986856046231552 : Int) = (8315956814467309677640495714477266359703538992842479464229811935568549426786895535848127073868603389390426013665762294314650138816755575612361 : Int) * 1 * 8757445066570600911107746665956925042912951711121500291840633067127753354017452046693275487424272667597634967516043766768886432635099665319911973712092463104 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogP6) / ((1 : Rat) - (q11EdgeS003G000082P00LogY ^ 2)))) = N3.frac (8315956814467309677640495714477266359703538992842479464229811935568549426786895535848127073868603389390426013665762294314650138816755575612361) (4378722533285300455553873332978462521456475855560750145920316533563876677008726023346637743712136333798817483758021883384443216317549832659955986856046231552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G000082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G000082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G000082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G000082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1264687390419 : Int) * 549755813888 - (632343695209 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G000082P00LogUp - q11EdgeS003G000082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1264687390418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (632343695209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1264687390418 : Int) = (1 : Int) * 1099511627776 * (632343695209 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G000082P00LogUp - q11EdgeS003G000082P00LogDown) / q11EdgeS003G000082P00LogDown) = N3.frac (1) (1264687390418) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4378722533285300455553873332978462521456475855560750145920316533563876677008726023346637743712136333798817483758021883384443216317549832659955986856046231552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((10283515381802518398160604464336440362247172073314847664498402697593489103311040954930298155571393505679742630260173414620670968853592 : Int) * 4378722533285300455553873332978462521456475855560750145920316533563876677008726023346637743712136333798817483758021883384443216317549832659955986856046231552 - (8315956814467309677640495714477266359703538992842479464229811935568549426786895535848127073868603389390426013665762294314650138816755575612361 : Int) * 73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785) * (153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320 : Int) = (21449435945887545562407504569540497549562202997032140977264728688981324727922918611888577818586577419856387772791856804490018276563587167294953832394020150149 : Int) * 73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785 * 4378722533285300455553873332978462521456475855560750145920316533563876677008726023346637743712136333798817483758021883384443216317549832659955986856046231552 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogP6) / ((1 : Rat) - (q11EdgeS003G000082P00LogY ^ 2))))) = N3.frac (21449435945887545562407504569540497549562202997032140977264728688981324727922918611888577818586577419856387772791856804490018276563587167294953832394020150149) (153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G000082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14615563265322257608831936517166727852914491171324372778626544826005524034052411157334549048416592758460866158631397811742354638205933012304159120556032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((21449435945887545562407504569540497549562202997032140977264728688981324727922918611888577818586577419856387772791856804490018276563587167294953832394020150149 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320) * (14615563265322257608831936517166727852914491171324372778626544826005524034052411157334549048416592758460866158631397811742354638205933012304159120556032000000000000000000000 : Int) = (22307050555606656633416483349450186208888141909847787566293470880521988433683316566474892259283789847917063178958544095204998087514639195756833889356393799690383442559709813 : Int) * 153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogP6) / ((1 : Rat) - (q11EdgeS003G000082P00LogY ^ 2))))) + ((q11EdgeS003G000082P00LogK : Rat) * L2.lo)) = N3.frac (22307050555606656633416483349450186208888141909847787566293470880521988433683316566474892259283789847917063178958544095204998087514639195756833889356393799690383442559709813) (14615563265322257608831936517166727852914491171324372778626544826005524034052411157334549048416592758460866158631397811742354638205933012304159120556032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4378722533285300455553873332978462521456475855560750145920316533563876677008726023346637743712136333798817483758021883384443216317549832659955986856046231552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((10283515381802518398160604464336440362247172073314847664498402697593489103311040954930298155571393505679742630260173414620670968853592 : Int) * 4378722533285300455553873332978462521456475855560750145920316533563876677008726023346637743712136333798817483758021883384443216317549832659955986856046231552 + (8315956814467309677640495714477266359703538992842479464229811935568549426786895535848127073868603389390426013665762294314650138816755575612361 : Int) * 73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785) * (153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320 : Int) = (21449435945888127679384517281217932384262216405677320224994227662543820814758408410348452901274086788751558575029114134310974879924189192804671005284313015419 : Int) * 73475270972386852750212599194778327439335334002188986904233920441033385435054401286617164309215361806826467313460249285410811065573785 * 4378722533285300455553873332978462521456475855560750145920316533563876677008726023346637743712136333798817483758021883384443216317549832659955986856046231552 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogP6) / ((1 : Rat) - (q11EdgeS003G000082P00LogY ^ 2))))) = N3.frac (21449435945888127679384517281217932384262216405677320224994227662543820814758408410348452901274086788751558575029114134310974879924189192804671005284313015419) (153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1264687390418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((21449435945888127679384517281217932384262216405677320224994227662543820814758408410348452901274086788751558575029114134310974879924189192804671005284313015419 : Int) * 1264687390418 + (1 : Int) * 153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320) * (153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320 : Int) = (21449435946009308051566714907440984200168288284200785703464616843151202692094000456513337913308729109332808524615466958627848384414498365330037143415488193659 : Int) * 153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320 * 1264687390418 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogP6) / ((1 : Rat) - (q11EdgeS003G000082P00LogY ^ 2))))) + ((q11EdgeS003G000082P00LogUp - q11EdgeS003G000082P00LogDown) / q11EdgeS003G000082P00LogDown)) = N3.frac (21449435946009308051566714907440984200168288284200785703464616843151202692094000456513337913308729109332808524615466958627848384414498365330037143415488193659) (153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G000082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (14615563265322257608831936517166727852914491171324372778626544826005524034052411157334549048416592758460866158631397811742354638205933012304159120556032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((21449435946009308051566714907440984200168288284200785703464616843151202692094000456513337913308729109332808524615466958627848384414498365330037143415488193659 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320) * (14615563265322257608831936517166727852914491171324372778626544826005524034052411157334549048416592758460866158631397811742354638205933012304159120556032000000000000000000000 : Int) = (22307050555618268809306997810512661192341401990230815320381094616336953727032153846936607143289599871330786685302715590404558952126643736188046728117122304996264648984415627 : Int) * 153255288664985515944385566654246188250976654944626255107211078674735683695305410817132321029924771682958611931530765918455512571114244143098459539961618104320 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogP6) / ((1 : Rat) - (q11EdgeS003G000082P00LogY ^ 2))))) + ((q11EdgeS003G000082P00LogUp - q11EdgeS003G000082P00LogDown) / q11EdgeS003G000082P00LogDown)) + ((q11EdgeS003G000082P00LogK : Rat) * L2.hi)) = N3.frac (22307050555618268809306997810512661192341401990230815320381094616336953727032153846936607143289599871330786685302715590404558952126643736188046728117122304996264648984415627) (14615563265322257608831936517166727852914491171324372778626544826005524034052411157334549048416592758460866158631397811742354638205933012304159120556032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14615563265322257608831936517166727852914491171324372778626544826005524034052411157334549048416592758460866158631397811742354638205933012304159120556032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1678133166818 : Int) * 14615563265322257608831936517166727852914491171324372778626544826005524034052411157334549048416592758460866158631397811742354638205933012304159120556032000000000000000000000 ≤ (22307050555606656633416483349450186208888141909847787566293470880521988433683316566474892259283789847917063178958544095204998087514639195756833889356393799690383442559709813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12531315778531810215036440446746490103154469303469945341504666853404820052692855738056809320214128634787655956767588301634824381579237951017806518701007742425132565830565888 rfl
  have hInt114 : (22307050555606656633416483349450186208888141909847787566293470880521988433683316566474892259283789847917063178958544095204998087514639195756833889356393799690383442559709813 : Int) * 1099511627776 < ((1678133166818 : Int)+1) * 14615563265322257608831936517166727852914491171324372778626544826005524034052411157334549048416592758460866158631397811742354638205933012304159120556032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2084247486790447393795496070420237749760021867854427437121877972600703981359555419277739728202464123673210201863809510107530256626695061286352601855024257574867434169434111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogP6) / ((1 : Rat) - (q11EdgeS003G000082P00LogY ^ 2))))) + ((q11EdgeS003G000082P00LogK : Rat) * L2.lo))) = N3.frac (1678133166818) 1099511627776 := root129_rdn_cert (1678133166818 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (14615563265322257608831936517166727852914491171324372778626544826005524034052411157334549048416592758460866158631397811742354638205933012304159120556032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1678133166820 : Int)-1) * 14615563265322257608831936517166727852914491171324372778626544826005524034052411157334549048416592758460866158631397811742354638205933012304159120556032000000000000000000000 < (22307050555618268809306997810512661192341401990230815320381094616336953727032153846936607143289599871330786685302715590404558952126643736188046728117122304996264648984415627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10683474928610330047073743417552418846063429592414184064604801658324720456053617542357466556837340634001053375105126699823536663198938242432072850617873804540091298901655551 rfl
  have hInt118 : (22307050555618268809306997810512661192341401990230815320381094616336953727032153846936607143289599871330786685302715590404558952126643736188046728117122304996264648984415627 : Int) * 1099511627776 ≤ (1678133166820 : Int) * 14615563265322257608831936517166727852914491171324372778626544826005524034052411157334549048416592758460866158631397811742354638205933012304159120556032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3932088336711927561758193099614309006851061578910188714021743167680803577998793614977082491579252124459812783526271111918817975006994769872086269938158195459908701098344448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogP6) / ((1 : Rat) - (q11EdgeS003G000082P00LogY ^ 2))))) + ((q11EdgeS003G000082P00LogUp - q11EdgeS003G000082P00LogDown) / q11EdgeS003G000082P00LogDown)) + ((q11EdgeS003G000082P00LogK : Rat) * L2.hi))) = N3.frac (1678133166820) 1099511627776 := root129_rup_cert (1678133166820 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G000082P00LogPositive.lo = N3.frac (839066583409) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G000082P00LogPositive.hi = N3.frac (419533291705) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1678133166818 : Int) * 549755813888 = (839066583409 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogP6) / ((1 : Rat) - (q11EdgeS003G000082P00LogY ^ 2))))) + ((q11EdgeS003G000082P00LogK : Rat) * L2.lo))) = q11EdgeS003G000082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1678133166820 : Int) * 274877906944 = (419533291705 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P00LogY * q11EdgeS003G000082P00LogP6) / ((1 : Rat) - (q11EdgeS003G000082P00LogY ^ 2))))) + ((q11EdgeS003G000082P00LogUp - q11EdgeS003G000082P00LogDown) / q11EdgeS003G000082P00LogDown)) + ((q11EdgeS003G000082P00LogK : Rat) * L2.hi))) = q11EdgeS003G000082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G000082P00LogValue : QI := ⟨((839066583409 : Rat) / 549755813888), ((419533291705 : Rat) / 274877906944)⟩
theorem q11EdgeS003G000082P00LogValue_exact : logI q11EdgeS003G000082P00LogArgument = q11EdgeS003G000082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082P00LogArgument q11EdgeS003G000082P00LogK q11EdgeS003G000082P00LogPositive q11EdgeS003G000082P00LogValue q11EdgeS003G000082P00LogK_exact q11EdgeS003G000082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P00LogArgument = N3.frac (117007402817808981925793371272636721184618401) (25431383460590469848806464288075360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt7 : (0 : Int) * 25431383460590469848806464288075360025000000 < (117007402817808981925793371272636721184618401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117007402817808981925793371272636721184618400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P00LogPositive.lo = N3.frac (839066583409) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G000082P00LogPositive.hi = N3.frac (419533291705) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G000082P00LogValue.lo = N3.frac (839066583409) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G000082P00LogValue.hi = N3.frac (419533291705) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (839066583409 : Int) * 549755813888 = (839066583409 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G000082P00LogPositive.lo = q11EdgeS003G000082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (419533291705 : Int) * 274877906944 = (419533291705 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G000082P00LogPositive.hi = q11EdgeS003G000082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082P00AtanMagnitude : Rat := ((10764809872112266010799 : Rat) / 1061259268550000000000)
def q11EdgeS003G000082P00AtanReduced : Rat := ((1061259268550000000000 : Rat) / 10764809872112266010799)
def q11EdgeS003G000082P00AtanRatio : Rat := ((1061259268550000000000 : Rat) / 10764809872112266010799)
def q11EdgeS003G000082P00AtanDown : Rat := ((3387388281 : Rat) / 34359738368)
def q11EdgeS003G000082P00AtanUp : Rat := ((108396424993 : Rat) / 1099511627776)
def q11EdgeS003G000082P00AtanIndex : Nat := 0
theorem q11EdgeS003G000082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082P00AtanArgument = q11EdgeS003G000082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082P00AtanArgument = N3.frac (10764809872112266010799) (1061259268550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (0 : Int) * 1061259268550000000000 ≤ (10764809872112266010799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10764809872112266010799 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082P00AtanMagnitude = N3.frac (10764809872112266010799) (1061259268550000000000) := rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10764809872112266010799 : Int) * 1061259268550000000000 = (10764809872112266010799 : Int) * 1061259268550000000000 := rfl
  have hBridge11 : q11EdgeS003G000082P00AtanArgument = q11EdgeS003G000082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082P00AtanMagnitude = q11EdgeS003G000082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G000082P00AtanMagnitude = N3.frac (10764809872112266010799) (1061259268550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (1 : Int) * 1061259268550000000000 < (10764809872112266010799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9703550603562266010798 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10764809872112266010799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10764809872112266010799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1061259268550000000000 * (10764809872112266010799 : Int) = (1061259268550000000000 : Int) * 1 * (10764809872112266010799 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082P00AtanMagnitude) = N3.frac (1061259268550000000000) (10764809872112266010799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082P00AtanReduced = N3.frac (1061259268550000000000) (10764809872112266010799) := rfl
  have hInt14 : (10764809872112266010799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10764809872112266010799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1061259268550000000000 : Int) * 10764809872112266010799 = (1061259268550000000000 : Int) * 10764809872112266010799 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082P00AtanMagnitude) = q11EdgeS003G000082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082P00AtanIndex_exact : atIdx q11EdgeS003G000082P00AtanReduced = q11EdgeS003G000082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G000082P00AtanReduced = N3.frac (1061259268550000000000) (10764809872112266010799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10764809872112266010799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10764809872112266010798 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1061259268550000000000 : Int) * 8 < (1 : Int) * 10764809872112266010799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2274735723712266010798 rfl
  have hBridge13 : q11EdgeS003G000082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G000082P00AtanIndex]
theorem q11EdgeS003G000082P00AtanRatio_exact : (q11EdgeS003G000082P00AtanReduced - (q11EdgeS003G000082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082P00AtanReduced * ((q11EdgeS003G000082P00AtanIndex : Rat) / 4)) = q11EdgeS003G000082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G000082P00AtanReduced = N3.frac (1061259268550000000000) (10764809872112266010799) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G000082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G000082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G000082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10764809872112266010799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10764809872112266010799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1061259268550000000000 : Int) * 1 - (0 : Int) * 10764809872112266010799) * (10764809872112266010799 : Int) = (1061259268550000000000 : Int) * 10764809872112266010799 * 1 := rfl
  have hBridge16 : (q11EdgeS003G000082P00AtanReduced - ((q11EdgeS003G000082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1061259268550000000000) (10764809872112266010799) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10764809872112266010799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061259268550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10764809872112266010799 * 1 := rfl
  have hBridge22 : (q11EdgeS003G000082P00AtanReduced * ((q11EdgeS003G000082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082P00AtanReduced * ((q11EdgeS003G000082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10764809872112266010799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10764809872112266010799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1061259268550000000000 : Int) * 1 * (10764809872112266010799 : Int) = (1061259268550000000000 : Int) * 10764809872112266010799 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082P00AtanReduced - ((q11EdgeS003G000082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P00AtanReduced * ((q11EdgeS003G000082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1061259268550000000000) (10764809872112266010799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082P00AtanRatio = N3.frac (1061259268550000000000) (10764809872112266010799) := rfl
  have hInt35 : (10764809872112266010799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10764809872112266010799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1061259268550000000000 : Int) * 10764809872112266010799 = (1061259268550000000000 : Int) * 10764809872112266010799 := rfl
  have hBridge38 : ((q11EdgeS003G000082P00AtanReduced - ((q11EdgeS003G000082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P00AtanReduced * ((q11EdgeS003G000082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082P00AtanDown_exact : rdn q11EdgeS003G000082P00AtanRatio = q11EdgeS003G000082P00AtanDown := by
  have hBridge1 : q11EdgeS003G000082P00AtanRatio = N3.frac (1061259268550000000000) (10764809872112266010799) := rfl
  have hInt2 : 0 < (10764809872112266010799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (108396424992 : Int) * 10764809872112266010799 ≤ (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219268002075134511392 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 < ((108396424992 : Int)+1) * 10764809872112266010799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10545541870037131499406 rfl
  have hBridge5 : (rdn q11EdgeS003G000082P00AtanRatio) = N3.frac (108396424992) 1099511627776 := root129_rdn_cert (108396424992 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108396424992 : Int) * 34359738368 = (3387388281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082P00AtanRatio) = q11EdgeS003G000082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082P00AtanUp_exact : rup q11EdgeS003G000082P00AtanRatio = q11EdgeS003G000082P00AtanUp := by
  have hBridge1 : q11EdgeS003G000082P00AtanRatio = N3.frac (1061259268550000000000) (10764809872112266010799) := rfl
  have hInt2 : 0 < (10764809872112266010799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((108396424993 : Int)-1) * 10764809872112266010799 < (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219268002075134511391 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 ≤ (108396424993 : Int) * 10764809872112266010799 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10545541870037131499407 rfl
  have hBridge5 : (rup q11EdgeS003G000082P00AtanRatio) = N3.frac (108396424993) 1099511627776 := root129_rup_cert (108396424993 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P00AtanUp = N3.frac (108396424993) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108396424993 : Int) * 1099511627776 = (108396424993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082P00AtanRatio) = q11EdgeS003G000082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082P00AtanH0 : Rat := ((880152861241442812051686730685421903921203302107666535628176780055267161929144645596061691254711240481090573 : Rat) / (385 * 2 ^ 350))
def q11EdgeS003G000082P00AtanH1 : Rat := ((743596023796763046785084597405860070504748849268429754213472544430150760618368832569641 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS003G000082P00AtanH2 : Rat := ((125830833547613292765889670186381366307161086734926275924094978093 : Rat) / (385 * 2 ^ 210))
def q11EdgeS003G000082P00AtanH3 : Rat := ((15216785441283109795417151858397031945517991 : Rat) / (77 * 2 ^ 140))
def q11EdgeS003G000082P00AtanH4 : Rat := ((12883238233595219123015 : Rat) / (99 * 2 ^ 70))
def q11EdgeS003G000082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P00AtanP1 : Rat := ((11474399366256134961 : Rat) / (1 * 2 ^ 70))
def q11EdgeS003G000082P00AtanP2 : Rat := ((131661840816339191624283274570246471521 : Rat) / (1 * 2 ^ 140))
def q11EdgeS003G000082P00AtanP3 : Rat := ((1510740542823118543277309762942697358469301827429418945681 : Rat) / (1 * 2 ^ 210))
def q11EdgeS003G000082P00AtanP4 : Rat := ((17334840327147040733141125004076007412666278652265103803336317790150664053441 : Rat) / (1 * 2 ^ 280))
def q11EdgeS003G000082P00AtanP5 : Rat := ((198906880863967295428265734454745000332124381136809029733539488460407800086346247039858212450801 : Rat) / (1 * 2 ^ 350))
def q11EdgeS003G000082P00AtanP6 : Rat := ((2282336987729490873079550951426844709694800255274357555447226371821315554680992624209840542293414749283781628553761 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS003G000082P00AtanH6_exact : hsum (-q11EdgeS003G000082P00AtanDown ^ 2) 6 0 = q11EdgeS003G000082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3387388281 : Int) * (3387388281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00AtanDown ^ 2) = (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) := pow_two q11EdgeS003G000082P00AtanDown
  have hBridge8 : (q11EdgeS003G000082P00AtanDown ^ 2) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P00AtanDown ^ 2)) = N3.frac (-11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082P00AtanH5_exact : hsum (-q11EdgeS003G000082P00AtanDown ^ 2) 5 1 = q11EdgeS003G000082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3387388281 : Int) * (3387388281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00AtanDown ^ 2) = (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) := pow_two q11EdgeS003G000082P00AtanDown
  have hBridge8 : (q11EdgeS003G000082P00AtanDown ^ 2) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P00AtanDown ^ 2)) = N3.frac (-11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11474399366256134961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH6)) = q11EdgeS003G000082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P00AtanDown ^ 2) 5 0 q11EdgeS003G000082P00AtanH6 q11EdgeS003G000082P00AtanH5 q11EdgeS003G000082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b5b2d33979e81097 : q11EdgeS003G000082P00AtanH4 = N3.frac (12883238233595219123015) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanH4_exact : hsum (-q11EdgeS003G000082P00AtanDown ^ 2) 4 2 = q11EdgeS003G000082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3387388281 : Int) * (3387388281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00AtanDown ^ 2) = (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) := pow_two q11EdgeS003G000082P00AtanDown
  have hBridge8 : (q11EdgeS003G000082P00AtanDown ^ 2) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P00AtanDown ^ 2)) = N3.frac (-11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P00AtanH4 = N3.frac (12883238233595219123015) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_b5b2d33979e81097
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11474399366256134961 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-11474399366256134961 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH5) = N3.frac (-11474399366256134961) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-11474399366256134961 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12883238233595219123015 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH5)) = N3.frac (12883238233595219123015) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12883238233595219123015 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12883238233595219123015 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH5)) = q11EdgeS003G000082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P00AtanDown ^ 2) 4 1 q11EdgeS003G000082P00AtanH5 q11EdgeS003G000082P00AtanH4 q11EdgeS003G000082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3e013d2d7db32081 : q11EdgeS003G000082P00AtanH3 = N3.frac (15216785441283109795417151858397031945517991) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanH3_exact : hsum (-q11EdgeS003G000082P00AtanDown ^ 2) 3 3 = q11EdgeS003G000082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3387388281 : Int) * (3387388281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00AtanDown ^ 2) = (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) := pow_two q11EdgeS003G000082P00AtanDown
  have hBridge8 : (q11EdgeS003G000082P00AtanDown ^ 2) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P00AtanDown ^ 2)) = N3.frac (-11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P00AtanH3 = N3.frac (15216785441283109795417151858397031945517991) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3e013d2d7db32081
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P00AtanH4 = N3.frac (12883238233595219123015) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_b5b2d33979e81097
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11474399366256134961 : Int) * (12883238233595219123015 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-16425268958099087769807779149816655691935 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH4) = N3.frac (-16425268958099087769807779149816655691935) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-16425268958099087769807779149816655691935 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15216785441283109795417151858397031945517991 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH4)) = N3.frac (15216785441283109795417151858397031945517991) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15216785441283109795417151858397031945517991 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15216785441283109795417151858397031945517991 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH4)) = q11EdgeS003G000082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P00AtanDown ^ 2) 3 2 q11EdgeS003G000082P00AtanH4 q11EdgeS003G000082P00AtanH3 q11EdgeS003G000082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ab4641ed53fd5cb7 : q11EdgeS003G000082P00AtanH2 = N3.frac (125830833547613292765889670186381366307161086734926275924094978093) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanH2_exact : hsum (-q11EdgeS003G000082P00AtanDown ^ 2) 2 4 = q11EdgeS003G000082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3387388281 : Int) * (3387388281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00AtanDown ^ 2) = (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) := pow_two q11EdgeS003G000082P00AtanDown
  have hBridge8 : (q11EdgeS003G000082P00AtanDown ^ 2) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P00AtanDown ^ 2)) = N3.frac (-11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P00AtanH2 = N3.frac (125830833547613292765889670186381366307161086734926275924094978093) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ab4641ed53fd5cb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P00AtanH3 = N3.frac (15216785441283109795417151858397031945517991) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3e013d2d7db32081
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11474399366256134961 : Int) * (15216785441283109795417151858397031945517991 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-174603473223914496008591374106924515301914983771874710749583351 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH3) = N3.frac (-174603473223914496008591374106924515301914983771874710749583351) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-174603473223914496008591374106924515301914983771874710749583351 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (125830833547613292765889670186381366307161086734926275924094978093 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH3)) = N3.frac (125830833547613292765889670186381366307161086734926275924094978093) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (125830833547613292765889670186381366307161086734926275924094978093 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (125830833547613292765889670186381366307161086734926275924094978093 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH3)) = q11EdgeS003G000082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P00AtanDown ^ 2) 2 3 q11EdgeS003G000082P00AtanH3 q11EdgeS003G000082P00AtanH2 q11EdgeS003G000082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_960b6c5cb3295eb3 : q11EdgeS003G000082P00AtanH1 = N3.frac (743596023796763046785084597405860070504748849268429754213472544430150760618368832569641) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanH1_exact : hsum (-q11EdgeS003G000082P00AtanDown ^ 2) 1 5 = q11EdgeS003G000082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3387388281 : Int) * (3387388281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00AtanDown ^ 2) = (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) := pow_two q11EdgeS003G000082P00AtanDown
  have hBridge8 : (q11EdgeS003G000082P00AtanDown ^ 2) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P00AtanDown ^ 2)) = N3.frac (-11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P00AtanH1 = N3.frac (743596023796763046785084597405860070504748849268429754213472544430150760618368832569641) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_960b6c5cb3295eb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P00AtanH2 = N3.frac (125830833547613292765889670186381366307161086734926275924094978093) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ab4641ed53fd5cb7
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11474399366256134961 : Int) * (125830833547613292765889670186381366307161086734926275924094978093 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-1443833236714215172969412240398236184192594588881320489491744439775796395212146409373 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH2) = N3.frac (-1443833236714215172969412240398236184192594588881320489491744439775796395212146409373) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-1443833236714215172969412240398236184192594588881320489491744439775796395212146409373 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (743596023796763046785084597405860070504748849268429754213472544430150760618368832569641 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH2)) = N3.frac (743596023796763046785084597405860070504748849268429754213472544430150760618368832569641) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (743596023796763046785084597405860070504748849268429754213472544430150760618368832569641 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (743596023796763046785084597405860070504748849268429754213472544430150760618368832569641 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH2)) = q11EdgeS003G000082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P00AtanDown ^ 2) 1 4 q11EdgeS003G000082P00AtanH2 q11EdgeS003G000082P00AtanH1 q11EdgeS003G000082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d3e94dbc8e336d8 : q11EdgeS003G000082P00AtanH0 = N3.frac (880152861241442812051686730685421903921203302107666535628176780055267161929144645596061691254711240481090573) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanH0_exact : hsum (-q11EdgeS003G000082P00AtanDown ^ 2) 0 6 = q11EdgeS003G000082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3387388281 : Int) * (3387388281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P00AtanDown ^ 2) = (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) := pow_two q11EdgeS003G000082P00AtanDown
  have hBridge8 : (q11EdgeS003G000082P00AtanDown ^ 2) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P00AtanDown ^ 2)) = N3.frac (-11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P00AtanH0 = N3.frac (880152861241442812051686730685421903921203302107666535628176780055267161929144645596061691254711240481090573) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_6d3e94dbc8e336d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P00AtanH1 = N3.frac (743596023796763046785084597405860070504748849268429754213472544430150760618368832569641) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_960b6c5cb3295eb3
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11474399366256134961 : Int) * (743596023796763046785084597405860070504748849268429754213472544430150760618368832569641 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-2844105914734719918479314005881568285474218722121697010794923108698145364922005510895451692687148842439667 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH1) = N3.frac (-2844105914734719918479314005881568285474218722121697010794923108698145364922005510895451692687148842439667) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-2844105914734719918479314005881568285474218722121697010794923108698145364922005510895451692687148842439667 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (880152861241442812051686730685421903921203302107666535628176780055267161929144645596061691254711240481090573 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH1)) = N3.frac (880152861241442812051686730685421903921203302107666535628176780055267161929144645596061691254711240481090573) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (880152861241442812051686730685421903921203302107666535628176780055267161929144645596061691254711240481090573 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (880152861241442812051686730685421903921203302107666535628176780055267161929144645596061691254711240481090573 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P00AtanDown ^ 2)) * q11EdgeS003G000082P00AtanH1)) = q11EdgeS003G000082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P00AtanDown ^ 2) 0 5 q11EdgeS003G000082P00AtanH1 q11EdgeS003G000082P00AtanH0 q11EdgeS003G000082P00AtanH1_exact hBridge33
theorem q11EdgeS003G000082P00AtanP0_exact : (q11EdgeS003G000082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G000082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fac3c399fbbb33c7 : q11EdgeS003G000082P00AtanP1 = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanP1_exact : (q11EdgeS003G000082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G000082P00AtanP1 = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_fac3c399fbbb33c7
  have hBridge2 : q11EdgeS003G000082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3387388281 : Int) * (3387388281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P00AtanDown ^ 2) = (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) := pow_two q11EdgeS003G000082P00AtanDown
  have hBridge10 : (q11EdgeS003G000082P00AtanDown ^ 2) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11474399366256134961 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P00AtanP0 * (q11EdgeS003G000082P00AtanDown ^ 2)) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11474399366256134961 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (11474399366256134961 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P00AtanP0 * (q11EdgeS003G000082P00AtanDown ^ 2)) = q11EdgeS003G000082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P00AtanDown ^ 2) 0 q11EdgeS003G000082P00AtanP0 q11EdgeS003G000082P00AtanP1 q11EdgeS003G000082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0027fc8ecbc48a5c : q11EdgeS003G000082P00AtanP2 = N3.frac (131661840816339191624283274570246471521) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanP2_exact : (q11EdgeS003G000082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G000082P00AtanP2 = N3.frac (131661840816339191624283274570246471521) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_0027fc8ecbc48a5c
  have hBridge2 : q11EdgeS003G000082P00AtanP1 = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_fac3c399fbbb33c7
  have hBridge3 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3387388281 : Int) * (3387388281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P00AtanDown ^ 2) = (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) := pow_two q11EdgeS003G000082P00AtanDown
  have hBridge10 : (q11EdgeS003G000082P00AtanDown ^ 2) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11474399366256134961 : Int) * (11474399366256134961 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (131661840816339191624283274570246471521 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P00AtanP1 * (q11EdgeS003G000082P00AtanDown ^ 2)) = N3.frac (131661840816339191624283274570246471521) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131661840816339191624283274570246471521 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (131661840816339191624283274570246471521 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P00AtanP1 * (q11EdgeS003G000082P00AtanDown ^ 2)) = q11EdgeS003G000082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P00AtanDown ^ 2) 1 q11EdgeS003G000082P00AtanP1 q11EdgeS003G000082P00AtanP2 q11EdgeS003G000082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a0ed101200a8b22 : q11EdgeS003G000082P00AtanP3 = N3.frac (1510740542823118543277309762942697358469301827429418945681) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanP3_exact : (q11EdgeS003G000082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G000082P00AtanP3 = N3.frac (1510740542823118543277309762942697358469301827429418945681) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_8a0ed101200a8b22
  have hBridge2 : q11EdgeS003G000082P00AtanP2 = N3.frac (131661840816339191624283274570246471521) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_0027fc8ecbc48a5c
  have hBridge3 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3387388281 : Int) * (3387388281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P00AtanDown ^ 2) = (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) := pow_two q11EdgeS003G000082P00AtanDown
  have hBridge10 : (q11EdgeS003G000082P00AtanDown ^ 2) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131661840816339191624283274570246471521 : Int) * (11474399366256134961 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (1510740542823118543277309762942697358469301827429418945681 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P00AtanP2 * (q11EdgeS003G000082P00AtanDown ^ 2)) = N3.frac (1510740542823118543277309762942697358469301827429418945681) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1510740542823118543277309762942697358469301827429418945681 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (1510740542823118543277309762942697358469301827429418945681 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P00AtanP2 * (q11EdgeS003G000082P00AtanDown ^ 2)) = q11EdgeS003G000082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P00AtanDown ^ 2) 2 q11EdgeS003G000082P00AtanP2 q11EdgeS003G000082P00AtanP3 q11EdgeS003G000082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_98366070bf421171 : q11EdgeS003G000082P00AtanP4 = N3.frac (17334840327147040733141125004076007412666278652265103803336317790150664053441) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanP4_exact : (q11EdgeS003G000082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G000082P00AtanP4 = N3.frac (17334840327147040733141125004076007412666278652265103803336317790150664053441) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_98366070bf421171
  have hBridge2 : q11EdgeS003G000082P00AtanP3 = N3.frac (1510740542823118543277309762942697358469301827429418945681) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_8a0ed101200a8b22
  have hBridge3 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3387388281 : Int) * (3387388281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P00AtanDown ^ 2) = (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) := pow_two q11EdgeS003G000082P00AtanDown
  have hBridge10 : (q11EdgeS003G000082P00AtanDown ^ 2) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1510740542823118543277309762942697358469301827429418945681 : Int) * (11474399366256134961 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (17334840327147040733141125004076007412666278652265103803336317790150664053441 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P00AtanP3 * (q11EdgeS003G000082P00AtanDown ^ 2)) = N3.frac (17334840327147040733141125004076007412666278652265103803336317790150664053441) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17334840327147040733141125004076007412666278652265103803336317790150664053441 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (17334840327147040733141125004076007412666278652265103803336317790150664053441 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P00AtanP3 * (q11EdgeS003G000082P00AtanDown ^ 2)) = q11EdgeS003G000082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P00AtanDown ^ 2) 3 q11EdgeS003G000082P00AtanP3 q11EdgeS003G000082P00AtanP4 q11EdgeS003G000082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce90fe5d370598d9 : q11EdgeS003G000082P00AtanP5 = N3.frac (198906880863967295428265734454745000332124381136809029733539488460407800086346247039858212450801) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanP5_exact : (q11EdgeS003G000082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G000082P00AtanP5 = N3.frac (198906880863967295428265734454745000332124381136809029733539488460407800086346247039858212450801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ce90fe5d370598d9
  have hBridge2 : q11EdgeS003G000082P00AtanP4 = N3.frac (17334840327147040733141125004076007412666278652265103803336317790150664053441) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_98366070bf421171
  have hBridge3 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3387388281 : Int) * (3387388281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P00AtanDown ^ 2) = (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) := pow_two q11EdgeS003G000082P00AtanDown
  have hBridge10 : (q11EdgeS003G000082P00AtanDown ^ 2) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17334840327147040733141125004076007412666278652265103803336317790150664053441 : Int) * (11474399366256134961 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (198906880863967295428265734454745000332124381136809029733539488460407800086346247039858212450801 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P00AtanP4 * (q11EdgeS003G000082P00AtanDown ^ 2)) = N3.frac (198906880863967295428265734454745000332124381136809029733539488460407800086346247039858212450801) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198906880863967295428265734454745000332124381136809029733539488460407800086346247039858212450801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (198906880863967295428265734454745000332124381136809029733539488460407800086346247039858212450801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P00AtanP4 * (q11EdgeS003G000082P00AtanDown ^ 2)) = q11EdgeS003G000082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P00AtanDown ^ 2) 4 q11EdgeS003G000082P00AtanP4 q11EdgeS003G000082P00AtanP5 q11EdgeS003G000082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2caa4f2f31c7bbba : q11EdgeS003G000082P00AtanP6 = N3.frac (2282336987729490873079550951426844709694800255274357555447226371821315554680992624209840542293414749283781628553761) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanP6_exact : (q11EdgeS003G000082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G000082P00AtanP6 = N3.frac (2282336987729490873079550951426844709694800255274357555447226371821315554680992624209840542293414749283781628553761) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_2caa4f2f31c7bbba
  have hBridge2 : q11EdgeS003G000082P00AtanP5 = N3.frac (198906880863967295428265734454745000332124381136809029733539488460407800086346247039858212450801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ce90fe5d370598d9
  have hBridge3 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3387388281 : Int) * (3387388281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (11474399366256134961 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P00AtanDown ^ 2) = (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanDown) := pow_two q11EdgeS003G000082P00AtanDown
  have hBridge10 : (q11EdgeS003G000082P00AtanDown ^ 2) = N3.frac (11474399366256134961) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (198906880863967295428265734454745000332124381136809029733539488460407800086346247039858212450801 : Int) * (11474399366256134961 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (2282336987729490873079550951426844709694800255274357555447226371821315554680992624209840542293414749283781628553761 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P00AtanP5 * (q11EdgeS003G000082P00AtanDown ^ 2)) = N3.frac (2282336987729490873079550951426844709694800255274357555447226371821315554680992624209840542293414749283781628553761) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2282336987729490873079550951426844709694800255274357555447226371821315554680992624209840542293414749283781628553761 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (2282336987729490873079550951426844709694800255274357555447226371821315554680992624209840542293414749283781628553761 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P00AtanP5 * (q11EdgeS003G000082P00AtanDown ^ 2)) = q11EdgeS003G000082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P00AtanDown ^ 2) 5 q11EdgeS003G000082P00AtanP5 q11EdgeS003G000082P00AtanP6 q11EdgeS003G000082P00AtanP5_exact hBridge19
def q11EdgeS003G000082P00AtanSeries : QI := ⟨((45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871 : Rat) / (5005 * 2 ^ 455)), ((45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS003G000082P00AtanShifted : QI := ⟨((45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871 : Rat) / (5005 * 2 ^ 455)), ((45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS003G000082P00AtanPositive : QI := ⟨((13078132164901166642549108069985226553383403701332802742636908452095691207557913130815158164522843265035269423796368890126080431971600198285141602550198539 : Rat) / (95462799072265625 * 2 ^ 455)), ((13078132164909357787350809634909391305090221039222689867669500506379556972871808894599065480984177135900951907282157035997252928277360276955008126978313973 : Rat) / (95462799072265625 * 2 ^ 455))⟩
def q11EdgeS003G000082P00AtanValue : QI := ⟨((1619061542717 : Rat) / 1099511627776), ((1619061542719 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e23f832a3df1df67 : q11EdgeS003G000082P00AtanSeries.lo = N3.frac (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aec814c9be672978 : q11EdgeS003G000082P00AtanSeries.hi = N3.frac (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanSeries_exact : atser q11EdgeS003G000082P00AtanRatio = q11EdgeS003G000082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082P00AtanRatio q11EdgeS003G000082P00AtanDown q11EdgeS003G000082P00AtanUp q11EdgeS003G000082P00AtanH0 q11EdgeS003G000082P00AtanP6 q11EdgeS003G000082P00AtanSeries
    q11EdgeS003G000082P00AtanDown_exact q11EdgeS003G000082P00AtanUp_exact q11EdgeS003G000082P00AtanH0_exact q11EdgeS003G000082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P00AtanDown = N3.frac (3387388281) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G000082P00AtanUp = N3.frac (108396424993) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G000082P00AtanH0 = N3.frac (880152861241442812051686730685421903921203302107666535628176780055267161929144645596061691254711240481090573) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_6d3e94dbc8e336d8
  have hBridge7 : q11EdgeS003G000082P00AtanP6 = N3.frac (2282336987729490873079550951426844709694800255274357555447226371821315554680992624209840542293414749283781628553761) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_2caa4f2f31c7bbba
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (3387388281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3387388281 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G000082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3387388281 : Int) * (880152861241442812051686730685421903921203302107666535628176780055267161929144645596061691254711240481090573 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (2981419487657882493075569197807001254883392012978012223042754998155526516642913924845997632709249042044619009079775013 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanH0) = N3.frac (2981419487657882493075569197807001254883392012978012223042754998155526516642913924845997632709249042044619009079775013) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3387388281 : Int) * (2282336987729490873079550951426844709694800255274357555447226371821315554680992624209840542293414749283781628553761 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (7731161565527718181566129273605693998427013471352167223125742325861672935929409108695850737843397985196435031926104989874841 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanP6) = N3.frac (7731161565527718181566129273605693998427013471352167223125742325861672935929409108695850737843397985196435031926104989874841) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7731161565527718181566129273605693998427013471352167223125742325861672935929409108695850737843397985196435031926104989874841 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (7731161565527718181566129273605693998427013471352167223125742325861672935929409108695850737843397985196435031926104989874841 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanP6) / (13 : Rat)) = N3.frac (7731161565527718181566129273605693998427013471352167223125742325861672935929409108695850737843397985196435031926104989874841) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2981419487657882493075569197807001254883392012978012223042754998155526516642913924845997632709249042044619009079775013 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (7731161565527718181566129273605693998427013471352167223125742325861672935929409108695850737843397985196435031926104989874841 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanH0) - ((q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanP6) / (13 : Rat))) = N3.frac (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2981419487657882493075569197807001254883392012978012223042754998155526516642913924845997632709249042044619009079775013 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (7731161565527718181566129273605693998427013471352167223125742325861672935929409108695850737843397985196435031926104989874841 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (45757905244645392503735778337581059510235504216810509391442276813556980936455258925047997565583440626406123026738917937821088207770056892441 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanH0) + ((q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanP6) / (13 : Rat))) = N3.frac (45757905244645392503735778337581059510235504216810509391442276813556980936455258925047997565583440626406123026738917937821088207770056892441) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((108396424993 : Int) * 34359738368 - (3387388281 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS003G000082P00AtanUp - q11EdgeS003G000082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((45757905244645392503735778337581059510235504216810509391442276813556980936455258925047997565583440626406123026738917937821088207770056892441 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanH0) + ((q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P00AtanUp - q11EdgeS003G000082P00AtanDown)) = N3.frac (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G000082P00AtanSeries.lo = N3.frac (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e23f832a3df1df67
  have hBridge52 : q11EdgeS003G000082P00AtanSeries.hi = N3.frac (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_aec814c9be672978
  have hInt53 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanH0) - ((q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanP6) / (13 : Rat))) = q11EdgeS003G000082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanH0) + ((q11EdgeS003G000082P00AtanDown * q11EdgeS003G000082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P00AtanUp - q11EdgeS003G000082P00AtanDown)) = q11EdgeS003G000082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_369195eeccbbcb17 : q11EdgeS003G000082P00AtanShifted.lo = N3.frac (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0050c2b11413ab6 : q11EdgeS003G000082P00AtanShifted.hi = N3.frac (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanShifted_exact : atanS q11EdgeS003G000082P00AtanReduced = q11EdgeS003G000082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082P00AtanReduced q11EdgeS003G000082P00AtanRatio q11EdgeS003G000082P00AtanIndex q11EdgeS003G000082P00AtanSeries q11EdgeS003G000082P00AtanShifted
    q11EdgeS003G000082P00AtanIndex_exact q11EdgeS003G000082P00AtanRatio_exact q11EdgeS003G000082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P00AtanSeries.lo = N3.frac (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e23f832a3df1df67
  have hBridge5 : q11EdgeS003G000082P00AtanSeries.hi = N3.frac (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_aec814c9be672978
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871 : Int) * 1) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871 : Int) * 1 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G000082P00AtanSeries.lo) = N3.frac (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281 : Int) * 1) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281 : Int) * 1 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G000082P00AtanSeries.hi) = N3.frac (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G000082P00AtanShifted.lo = N3.frac (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_369195eeccbbcb17
  have hBridge17 : q11EdgeS003G000082P00AtanShifted.hi = N3.frac (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b0050c2b11413ab6
  have hInt18 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G000082P00AtanSeries.lo) = q11EdgeS003G000082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G000082P00AtanSeries.hi) = q11EdgeS003G000082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G000082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_440fd9fb3a9232c3 : q11EdgeS003G000082P00AtanPositive.lo = N3.frac (13078132164901166642549108069985226553383403701332802742636908452095691207557913130815158164522843265035269423796368890126080431971600198285141602550198539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac75c48f2af5001f : q11EdgeS003G000082P00AtanPositive.hi = N3.frac (13078132164909357787350809634909391305090221039222689867669500506379556972871808894599065480984177135900951907282157035997252928277360276955008126978313973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G000082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P00AtanPositive_exact : atanP q11EdgeS003G000082P00AtanMagnitude = q11EdgeS003G000082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082P00AtanMagnitude q11EdgeS003G000082P00AtanReduced q11EdgeS003G000082P00AtanShifted q11EdgeS003G000082P00AtanPositive
    q11EdgeS003G000082P00AtanReduced_exact q11EdgeS003G000082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P00AtanMagnitude = N3.frac (10764809872112266010799) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (1 : Int) * 1061259268550000000000 < (10764809872112266010799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9703550603562266010798 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082P00AtanShifted.lo = N3.frac (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_369195eeccbbcb17
  have hBridge24 : q11EdgeS003G000082P00AtanShifted.hi = N3.frac (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b0050c2b11413ab6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) - (45757905245068891399581563200013614533173618655766178567536513933879498340659854251145628066172889842182222226823678771892799172034095456281 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13078132164901166642549108069985226553383403701332802742636908452095691207557913130815158164522843265035269423796368890126080431971600198285141602550198539 : Int) * 100000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P00AtanShifted.hi) = N3.frac (13078132164901166642549108069985226553383403701332802742636908452095691207557913130815158164522843265035269423796368890126080431971600198285141602550198539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) - (45757905244639439509330321994581253590694827832431720591069335644795174114864345436887331920569744821337983610290316682846505106927853264871 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13078132164909357787350809634909391305090221039222689867669500506379556972871808894599065480984177135900951907282157035997252928277360276955008126978313973 : Int) * 200000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P00AtanShifted.lo) = N3.frac (13078132164909357787350809634909391305090221039222689867669500506379556972871808894599065480984177135900951907282157035997252928277360276955008126978313973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082P00AtanPositive.lo = N3.frac (13078132164901166642549108069985226553383403701332802742636908452095691207557913130815158164522843265035269423796368890126080431971600198285141602550198539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_440fd9fb3a9232c3
  have hBridge46 : q11EdgeS003G000082P00AtanPositive.hi = N3.frac (13078132164909357787350809634909391305090221039222689867669500506379556972871808894599065480984177135900951907282157035997252928277360276955008126978313973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ac75c48f2af5001f
  have hInt47 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (13078132164901166642549108069985226553383403701332802742636908452095691207557913130815158164522843265035269423796368890126080431971600198285141602550198539 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13078132164901166642549108069985226553383403701332802742636908452095691207557913130815158164522843265035269423796368890126080431971600198285141602550198539 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P00AtanShifted.hi) = q11EdgeS003G000082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (13078132164909357787350809634909391305090221039222689867669500506379556972871808894599065480984177135900951907282157035997252928277360276955008126978313973 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13078132164909357787350809634909391305090221039222689867669500506379556972871808894599065480984177135900951907282157035997252928277360276955008126978313973 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P00AtanShifted.lo) = q11EdgeS003G000082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082P00AtanValue_exact : atanI q11EdgeS003G000082P00AtanArgument = q11EdgeS003G000082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082P00AtanArgument q11EdgeS003G000082P00AtanMagnitude q11EdgeS003G000082P00AtanPositive q11EdgeS003G000082P00AtanValue
    q11EdgeS003G000082P00AtanMagnitude_exact q11EdgeS003G000082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P00AtanArgument = N3.frac (10764809872112266010799) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (0 : Int) * 1061259268550000000000 ≤ (10764809872112266010799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10764809872112266010799 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P00AtanPositive.lo = N3.frac (13078132164901166642549108069985226553383403701332802742636908452095691207557913130815158164522843265035269423796368890126080431971600198285141602550198539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_440fd9fb3a9232c3
  have hBridge10 : q11EdgeS003G000082P00AtanPositive.hi = N3.frac (13078132164909357787350809634909391305090221039222689867669500506379556972871808894599065480984177135900951907282157035997252928277360276955008126978313973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ac75c48f2af5001f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1619061542717 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) ≤ (13078132164901166642549108069985226553383403701332802742636908452095691207557913130815158164522843265035269423796368890126080431971600198285141602550198539 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3098411577178049792611406155489211448659486034191760672113645804479815306080718230299808958378942497261981166926551972443920480537821614626028367867019264 rfl
  have hInt13 : (13078132164901166642549108069985226553383403701332802742636908452095691207557913130815158164522843265035269423796368890126080431971600198285141602550198539 : Int) * 1099511627776 < ((1619061542717 : Int)+1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5783003987029744365590170159157914270188109205652054981472434388144939667082261765421837059253837399299582360025015948838649541804015185373971632132980735 rfl
  have hBridge14 : (rdn q11EdgeS003G000082P00AtanPositive.lo) = N3.frac (1619061542717) 1099511627776 := root129_rdn_cert (1619061542717 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1619061542719 : Int)-1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) < (13078132164909357787350809634909391305090221039222689867669500506379556972871808894599065480984177135900951907282157035997252928277360276955008126978313973 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3223254967238064018744761987207691229420684687838071676744567206016591162952460870495327460475692275329580469072789057988961161418744009234896705235714047 rfl
  have hInt17 : (13078132164909357787350809634909391305090221039222689867669500506379556972871808894599065480984177135900951907282157035997252928277360276955008126978313973 : Int) * 1099511627776 ≤ (1619061542719 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5658160596969730139456814327439434489426910552005743976841512986608163810210519125226318557157087621231983057878778863293608860923092790765103294764285952 rfl
  have hBridge18 : (rup q11EdgeS003G000082P00AtanPositive.hi) = N3.frac (1619061542719) 1099511627776 := root129_rup_cert (1619061542719 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082P00AtanValue.lo = N3.frac (1619061542717) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G000082P00AtanValue.hi = N3.frac (1619061542719) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619061542717 : Int) * 1099511627776 = (1619061542717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082P00AtanPositive.lo) = q11EdgeS003G000082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619061542719 : Int) * 1099511627776 = (1619061542719 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082P00AtanPositive.hi) = q11EdgeS003G000082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082P00 : EV := ⟨⟨((-215230468099 : Rat) / 1099511627776), ((-215230468095 : Rat) / 1099511627776)⟩, ⟨((839066583409 : Rat) / 1099511627776), ((419533291705 : Rat) / 549755813888)⟩, ⟨((1619061542717 : Rat) / 1099511627776), ((1619061542719 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G000082P00AtU_exact : edge q11EdgeS003G000082P00U q11EdgeS003G000082Y = q11EdgeS003G000082P00 := by
  refine q11Edge082_exact q11EdgeS003G000082P00U q11EdgeS003G000082Y q11EdgeS003G000082P00LogArgument q11EdgeS003G000082P00AtanArgument q11EdgeS003G000082P00LogValue q11EdgeS003G000082P00AtanValue q11EdgeS003G000082P00
    q11EdgeS003G000082P00LogArgument_exact q11EdgeS003G000082P00AtanArgument_exact q11EdgeS003G000082P00LogValue_exact q11EdgeS003G000082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P00U = N3.frac (10764809872112266010799) (5042953842797936005000) := rfl
  have hBridge5 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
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
  have hInt17 : 0 < (5042953842797936005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5042953842797936004999 rfl
  have hInt18 : (0 : Int) * 5042953842797936005000 ≤ (10764809872112266010799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10764809872112266010799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082P00LogValue.lo = N3.frac (839066583409) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G000082P00LogValue.hi = N3.frac (419533291705) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (839066583409 : Int) * (1099511627776 : Int) = (839066583409 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.lo) = N3.frac (839066583409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (419533291705 : Int) * (549755813888 : Int) = (419533291705 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.hi) = N3.frac (419533291705) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082P00AtanValue.lo = N3.frac (1619061542717) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G000082P00AtanValue.hi = N3.frac (1619061542719) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((839066583409 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-260445044367 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.lo) - (1 : Rat)) = N3.frac (-260445044367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10764809872112266010799 : Int) * (-260445044367 : Int) * (5544786388493993031110628474880000 : Int) = (-2803641384744598717187451656119233 : Int) * 5042953842797936005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2803641384744598717187451656119233) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (1619061542717 : Int) * (8663728732021864111110356992 : Int) = (2684756357126996874453671875 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082P00AtanValue.lo) = N3.frac (2684756357126996874453671875) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2803641384744598717187451656119233 : Int) * 8663728732021864111110356992 + (2684756357126996874453671875 : Int) * 5544786388493993031110628474880000) * (5544786388493993031110628474880000 : Int) = (-1085397316183320717537101656119233 : Int) * 5544786388493993031110628474880000 * 8663728732021864111110356992 := rfl
  have hBridge57 : ((q11EdgeS003G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P00AtanValue.lo)) = N3.frac (-1085397316183320717537101656119233) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((419533291705 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-130222522183 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.hi) - (1 : Rat)) = N3.frac (-130222522183) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2772393194246996515555314237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10764809872112266010799 : Int) * (-130222522183 : Int) * (2772393194246996515555314237440000 : Int) = (-1401820692366916953657669695054217 : Int) * 5042953842797936005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1401820692366916953657669695054217) (2772393194246996515555314237440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (1619061542719 : Int) * (8663728732021864111110356992 : Int) = (2684756357130313309667890625 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082P00AtanValue.hi) = N3.frac (2684756357130313309667890625) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2772393194246996515555314237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2772393194246996515555314237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1401820692366916953657669695054217 : Int) * 8663728732021864111110356992 + (2684756357130313309667890625 : Int) * 2772393194246996515555314237440000) * (2772393194246996515555314237440000 : Int) = (-542698658085216694563944695054217 : Int) * 2772393194246996515555314237440000 * 8663728732021864111110356992 := rfl
  have hBridge77 : ((q11EdgeS003G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P00AtanValue.hi)) = N3.frac (-542698658085216694563944695054217) (2772393194246996515555314237440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5544786388493993031110628474880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-215230468099 : Int) * 5544786388493993031110628474880000 ≤ (-1085397316183320717537101656119233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4101077975301484909657595882504192 rfl
  have hInt80 : (-1085397316183320717537101656119233 : Int) * 1099511627776 < ((-215230468099 : Int)+1) * 5544786388493993031110628474880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1443708413192508121453032592375807 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P00AtanValue.lo))) = N3.frac (-215230468099) 1099511627776 := root129_rdn_cert (-215230468099 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2772393194246996515555314237440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-215230468095 : Int)-1) * 2772393194246996515555314237440000 < (-542698658085216694563944695054217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818243123358186525882418471108607 rfl
  have hInt84 : (-542698658085216694563944695054217 : Int) * 1099511627776 ≤ (-215230468095 : Int) * 2772393194246996515555314237440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1954150070888809989672895766331392 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P00AtanValue.hi))) = N3.frac (-215230468095) 1099511627776 := root129_rup_cert (-215230468095 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082P00.g.lo = N3.frac (-215230468099) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-215230468099 : Int) * 1099511627776 = (-215230468099 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P00AtanValue.lo))) = q11EdgeS003G000082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082P00.g.hi = N3.frac (-215230468095) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-215230468095 : Int) * 1099511627776 = (-215230468095 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P00AtanValue.hi))) = q11EdgeS003G000082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082P00.l.lo = N3.frac (839066583409) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (839066583409 : Int) * 1099511627776 = (839066583409 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.lo) = q11EdgeS003G000082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082P00.l.hi = N3.frac (419533291705) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (419533291705 : Int) * 549755813888 = (419533291705 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P00LogValue.hi) = q11EdgeS003G000082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082P00.a.lo = N3.frac (1619061542717) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1619061542717 : Int) * 1099511627776 = (1619061542717 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G000082P00AtanValue.lo = q11EdgeS003G000082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082P00.a.hi = N3.frac (1619061542719) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1619061542719 : Int) * 1099511627776 = (1619061542719 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G000082P00AtanValue.hi = q11EdgeS003G000082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082P00_exact : edge (q11EdgeS003G000082X - pinnedEdge 0) q11EdgeS003G000082Y = q11EdgeS003G000082P00 := by
  rw [q11EdgeS003G000082P00U_exact]
  exact q11EdgeS003G000082P00AtU_exact

end Li2Lean.P0.Q11Data
end
