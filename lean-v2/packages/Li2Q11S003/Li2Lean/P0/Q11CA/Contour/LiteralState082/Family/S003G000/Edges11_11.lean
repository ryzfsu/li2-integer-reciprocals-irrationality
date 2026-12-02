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
def q11EdgeS003G000082F02U : Rat := ((24632932939806590024549 : Rat) / 5042953842797936005000)
def q11EdgeS003G000082F02LogArgument : Rat := ((607907656452091814708716848906723956422653401 : Rat) / 25431383460590469848806464288075360025000000)
def q11EdgeS003G000082F02AtanArgument : Rat := ((24632932939806590024549 : Rat) / 1061259268550000000000)
theorem q11EdgeS003G000082F02U_exact : q11EdgeS003G000082X + frequencyEdge 2 = q11EdgeS003G000082F02U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 2 + (5 : Int) * 5042953842797936005000) * (5042953842797936005000 : Int) = (24632932939806590024549 : Int) * 5042953842797936005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G000082X + frequencyEdge 2) = N3.frac (24632932939806590024549) (5042953842797936005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082F02U = N3.frac (24632932939806590024549) (5042953842797936005000) := rfl
  have hInt9 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24632932939806590024549 : Int) * 5042953842797936005000 = (24632932939806590024549 : Int) * 5042953842797936005000 := rfl
  have hBridge12 : (q11EdgeS003G000082X + frequencyEdge 2) = q11EdgeS003G000082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082F02LogArgument_exact : q11EdgeS003G000082F02U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082F02LogArgument := by
  have hBridge1 : q11EdgeS003G000082F02U = N3.frac (24632932939806590024549) (5042953842797936005000) := rfl
  have hInt2 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24632932939806590024549 : Int) * (24632932939806590024549 : Int) * (25431383460590469848806464288075360025000000 : Int) = (606781385217008533689614348906723956422653401 : Int) * 5042953842797936005000 * 5042953842797936005000 := rfl
  have hBridge6 : (q11EdgeS003G000082F02U * q11EdgeS003G000082F02U) = N3.frac (606781385217008533689614348906723956422653401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02U ^ 2) = (q11EdgeS003G000082F02U * q11EdgeS003G000082F02U) := pow_two q11EdgeS003G000082F02U
  have hBridge8 : (q11EdgeS003G000082F02U ^ 2) = N3.frac (606781385217008533689614348906723956422653401) (25431383460590469848806464288075360025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((606781385217008533689614348906723956422653401 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 25431383460590469848806464288075360025000000) * (25431383460590469848806464288075360025000000 : Int) = (607907656452091814708716848906723956422653401 : Int) * 25431383460590469848806464288075360025000000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082F02U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (607907656452091814708716848906723956422653401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082F02LogArgument = N3.frac (607907656452091814708716848906723956422653401) (25431383460590469848806464288075360025000000) := rfl
  have hInt23 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (607907656452091814708716848906723956422653401 : Int) * 25431383460590469848806464288075360025000000 = (607907656452091814708716848906723956422653401 : Int) * 25431383460590469848806464288075360025000000 := rfl
  have hBridge26 : ((q11EdgeS003G000082F02U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082F02AtanArgument_exact : q11EdgeS003G000082F02U / q11EdgeS003G000082Y = q11EdgeS003G000082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G000082F02U = N3.frac (24632932939806590024549) (5042953842797936005000) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24632932939806590024549 : Int) * 1008590768559587201 * (1061259268550000000000 : Int) = (24632932939806590024549 : Int) * 5042953842797936005000 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082F02U / q11EdgeS003G000082Y) = N3.frac (24632932939806590024549) (1061259268550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082F02AtanArgument = N3.frac (24632932939806590024549) (1061259268550000000000) := rfl
  have hInt10 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24632932939806590024549 : Int) * 1061259268550000000000 = (24632932939806590024549 : Int) * 1061259268550000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082F02U / q11EdgeS003G000082Y) = q11EdgeS003G000082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082F02LogK : Int := 5
def q11EdgeS003G000082F02LogDown : Rat := ((821329600883 : Rat) / 1099511627776)
def q11EdgeS003G000082F02LogUp : Rat := ((205332400221 : Rat) / 274877906944)
def q11EdgeS003G000082F02LogY : Rat := ((-278182026893 : Rat) / 1920841228659)
theorem q11EdgeS003G000082F02LogK_exact : logRed q11EdgeS003G000082F02LogArgument = q11EdgeS003G000082F02LogK := by
  have hBridge1 : q11EdgeS003G000082F02LogArgument = N3.frac (607907656452091814708716848906723956422653401) (25431383460590469848806464288075360025000000) := rfl
  have hInt2 : (25431383460590469848806464288075360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12416057595400739101374258467330171029906601 : Int) * 607907656452091814708716848906723956422653401 + (-296791422570096047429289919958205206243522145 : Int) * 25431383460590469848806464288075360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082F02LogArgument.num = (607907656452091814708716848906723956422653401 : Int) ∧ q11EdgeS003G000082F02LogArgument.den = (25431383460590469848806464288075360025000000 : Nat) := N3.canonical hInt2 (12416057595400739101374258467330171029906601) (-296791422570096047429289919958205206243522145) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 607907656452091814708716848906723956422653401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (607907656452091814708716848906723956422653401 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 607907656452091814708716848906723956422653401 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25431383460590469848806464288075360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25431383460590469848806464288075360025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25431383460590469848806464288075360025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (406902135369447517580903428609205760400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (607907656452091814708716848906723956422653401 : Int) * 1 * (406902135369447517580903428609205760400000000 : Int) = (607907656452091814708716848906723956422653401 : Int) * 25431383460590469848806464288075360025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082F02LogArgument / pow2z (4 : Int)) = N3.frac (607907656452091814708716848906723956422653401) (406902135369447517580903428609205760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (406902135369447517580903428609205760400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406902135369447517580903428609205760399999999 rfl
  have hInt41 : (4 : Int) * 406902135369447517580903428609205760400000000 < (607907656452091814708716848906723956422653401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196114427878485373802536832283348827667960202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G000082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G000082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 607907656452091814708716848906723956422653401 : Int) - (Nat.log2 25431383460590469848806464288075360025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G000082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G000082F02LogDown_exact : rdn (q11EdgeS003G000082F02LogArgument / pow2z q11EdgeS003G000082F02LogK) = q11EdgeS003G000082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G000082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G000082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F02LogArgument = N3.frac (607907656452091814708716848906723956422653401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (813804270738895035161806857218411520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (607907656452091814708716848906723956422653401 : Int) * 1 * (813804270738895035161806857218411520800000000 : Int) = (607907656452091814708716848906723956422653401 : Int) * 25431383460590469848806464288075360025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F02LogArgument / pow2z q11EdgeS003G000082F02LogK) = N3.frac (607907656452091814708716848906723956422653401) (813804270738895035161806857218411520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (813804270738895035161806857218411520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (821329600883 : Int) * 813804270738895035161806857218411520800000000 ≤ (607907656452091814708716848906723956422653401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 275325416709964473379001379853477908172466176 rfl
  have hInt18 : (607907656452091814708716848906723956422653401 : Int) * 1099511627776 < ((821329600883 : Int)+1) * 813804270738895035161806857218411520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538478854028930561782805477364933612627533823 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082F02LogArgument / pow2z q11EdgeS003G000082F02LogK)) = N3.frac (821329600883) 1099511627776 := root129_rdn_cert (821329600883 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082F02LogDown = N3.frac (821329600883) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821329600883 : Int) * 1099511627776 = (821329600883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082F02LogArgument / pow2z q11EdgeS003G000082F02LogK)) = q11EdgeS003G000082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082F02LogUp_exact : rup (q11EdgeS003G000082F02LogArgument / pow2z q11EdgeS003G000082F02LogK) = q11EdgeS003G000082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G000082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G000082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F02LogArgument = N3.frac (607907656452091814708716848906723956422653401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (813804270738895035161806857218411520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (607907656452091814708716848906723956422653401 : Int) * 1 * (813804270738895035161806857218411520800000000 : Int) = (607907656452091814708716848906723956422653401 : Int) * 25431383460590469848806464288075360025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F02LogArgument / pow2z q11EdgeS003G000082F02LogK) = N3.frac (607907656452091814708716848906723956422653401) (813804270738895035161806857218411520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (813804270738895035161806857218411520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((821329600884 : Int)-1) * 813804270738895035161806857218411520800000000 < (607907656452091814708716848906723956422653401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275325416709964473379001379853477908172466175 rfl
  have hInt18 : (607907656452091814708716848906723956422653401 : Int) * 1099511627776 ≤ (821329600884 : Int) * 813804270738895035161806857218411520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 538478854028930561782805477364933612627533824 rfl
  have hBridge19 : (rup (q11EdgeS003G000082F02LogArgument / pow2z q11EdgeS003G000082F02LogK)) = N3.frac (821329600884) 1099511627776 := root129_rup_cert (821329600884 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082F02LogUp = N3.frac (205332400221) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821329600884 : Int) * 274877906944 = (205332400221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082F02LogArgument / pow2z q11EdgeS003G000082F02LogK)) = q11EdgeS003G000082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082F02LogY_exact : logCoordinate q11EdgeS003G000082F02LogDown = q11EdgeS003G000082F02LogY := by
  have hBridge1 : q11EdgeS003G000082F02LogDown = N3.frac (821329600883) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((821329600883 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-278182026893 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082F02LogDown - (1 : Rat)) = N3.frac (-278182026893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((821329600883 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1920841228659 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082F02LogDown + (1 : Rat)) = N3.frac (1920841228659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-278182026893 : Int) * 1099511627776 * (1920841228659 : Int) = (-278182026893 : Int) * 1099511627776 * (1920841228659 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082F02LogDown - (1 : Rat)) / (q11EdgeS003G000082F02LogDown + (1 : Rat))) = N3.frac (-278182026893) (1920841228659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082F02LogDown = ((q11EdgeS003G000082F02LogDown - (1 : Rat)) / (q11EdgeS003G000082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082F02LogDown = N3.frac (-278182026893) (1920841228659) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt23 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-278182026893 : Int) * 1920841228659 = (-278182026893 : Int) * 1920841228659 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082F02LogDown = q11EdgeS003G000082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082F02LogH0 : Rat := ((88372750704174510465955895126209992137395968633437414234940510879470895347336489865041117735468222964350267463106421160345124 : Rat) / 87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795)
def q11EdgeS003G000082F02LogH1 : Rat := ((8029034422320324166028855010375686262502182515743316584177655242202463656443412789627638674461712121 : Rat) / 23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195)
def q11EdgeS003G000082F02LogH2 : Rat := ((1308828189416326941793361471914314849685904668732888278456576877795869139744 : Rat) / 6445970111966729861471678459529539326470270535099267867125609907883676728595)
def q11EdgeS003G000082F02LogH3 : Rat := ((50743958411411571281056651677848234180450931826445 : Rat) / 349410012385477672055780888656980842808186804363999)
def q11EdgeS003G000082F02LogH4 : Rat := ((1528978090505743108497116 : Rat) / 13528647094292794650773697)
def q11EdgeS003G000082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082F02LogP1 : Rat := ((77385240086297775233449 : Rat) / 3689631025716216722938281)
def q11EdgeS003G000082F02LogP2 : Rat := ((5988475383213948103260319795762883606448435601 : Rat) / 13613377105927701508666787869752500369150135234961)
def q11EdgeS003G000082F02LogP3 : Rat := ((463419605280895447929984289884610545897887415429454299638868617617849 : Rat) / 50228338534805687232246845139191215530937173000773515847732025256236442041)
def q11EdgeS003G000082F02LogP4 : Rat := ((35861837415359442588273708066155920826642832477783532527964256070433815162900408900244231201 : Rat) / 185324036228196481982577448209143455372800609052255097604265428876710008776656648989994794676671521)
def q11EdgeS003G000082F02LogP5 : Rat := ((2775176898323366935688962887775920420489471630324544056313719055341506154026096387549807440750084906584993304642249 : Rat) / 683777313878509893627825412711508485997760315016080124960757299694516152233603823388496308031640947526909057585396193395401)
def q11EdgeS003G000082F02LogP6 : Rat := ((214757730558700940130925027216849945002768007639562778553888006967158877544241681205353541088555359908748943013167894942643361671403386801 : Rat) / 2522885991967045931264281170125743031071657934377968288854055870970456465197809994176291624679372908915986537335522293970989076081240279830752245681)
theorem q11EdgeS003G000082F02LogH6_exact : hsum (q11EdgeS003G000082F02LogY ^ 2) 6 0 = q11EdgeS003G000082F02LogH6 := by
  have hBridge1 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt2 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge6 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge8 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082F02LogH5_exact : hsum (q11EdgeS003G000082F02LogY ^ 2) 5 1 = q11EdgeS003G000082F02LogH5 := by
  have hBridge1 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt2 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge6 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge8 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77385240086297775233449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3689631025716216722938281 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH6)) = q11EdgeS003G000082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F02LogY ^ 2) 5 0 q11EdgeS003G000082F02LogH6 q11EdgeS003G000082F02LogH5 q11EdgeS003G000082F02LogH6_exact hBridge32
theorem q11EdgeS003G000082F02LogH4_exact : hsum (q11EdgeS003G000082F02LogY ^ 2) 4 2 = q11EdgeS003G000082F02LogH4 := by
  have hBridge1 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt2 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge6 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge8 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F02LogH4 = N3.frac (1528978090505743108497116) (13528647094292794650773697) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40585941282878383952321091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77385240086297775233449 : Int) * (1 : Int) * (40585941282878383952321091 : Int) = (77385240086297775233449 : Int) * 3689631025716216722938281 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH5) = N3.frac (77385240086297775233449) (40585941282878383952321091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40585941282878383952321091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13528647094292794650773697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40585941282878383952321091 + (77385240086297775233449 : Int) * 9) * (13528647094292794650773697 : Int) = (1528978090505743108497116 : Int) * 9 * 40585941282878383952321091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH5)) = N3.frac (1528978090505743108497116) (13528647094292794650773697) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13528647094292794650773697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13528647094292794650773697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1528978090505743108497116 : Int) * 13528647094292794650773697 = (1528978090505743108497116 : Int) * 13528647094292794650773697 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH5)) = q11EdgeS003G000082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F02LogY ^ 2) 4 1 q11EdgeS003G000082F02LogH5 q11EdgeS003G000082F02LogH4 q11EdgeS003G000082F02LogH5_exact hBridge32
theorem q11EdgeS003G000082F02LogH3_exact : hsum (q11EdgeS003G000082F02LogY ^ 2) 3 3 = q11EdgeS003G000082F02LogH3 := by
  have hBridge1 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt2 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge6 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge8 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F02LogH3 = N3.frac (50743958411411571281056651677848234180450931826445) (349410012385477672055780888656980842808186804363999) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F02LogH4 = N3.frac (1528978090505743108497116) (13528647094292794650773697) := rfl
  have hInt19 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13528647094292794650773697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49915716055068238865111555522425834686883829194857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77385240086297775233449 : Int) * (1528978090505743108497116 : Int) * (49915716055068238865111555522425834686883829194857 : Int) = (118320336620476059420728022203199927652443233084 : Int) * 3689631025716216722938281 * 13528647094292794650773697 := rfl
  have hBridge23 : ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH4) = N3.frac (118320336620476059420728022203199927652443233084) (49915716055068238865111555522425834686883829194857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49915716055068238865111555522425834686883829194857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (349410012385477672055780888656980842808186804363999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49915716055068238865111555522425834686883829194857 + (118320336620476059420728022203199927652443233084 : Int) * 7) * (349410012385477672055780888656980842808186804363999 : Int) = (50743958411411571281056651677848234180450931826445 : Int) * 7 * 49915716055068238865111555522425834686883829194857 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH4)) = N3.frac (50743958411411571281056651677848234180450931826445) (349410012385477672055780888656980842808186804363999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (349410012385477672055780888656980842808186804363999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (349410012385477672055780888656980842808186804363999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50743958411411571281056651677848234180450931826445 : Int) * 349410012385477672055780888656980842808186804363999 = (50743958411411571281056651677848234180450931826445 : Int) * 349410012385477672055780888656980842808186804363999 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH4)) = q11EdgeS003G000082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F02LogY ^ 2) 3 2 q11EdgeS003G000082F02LogH4 q11EdgeS003G000082F02LogH3 q11EdgeS003G000082F02LogH4_exact hBridge32
theorem q11EdgeS003G000082F02LogH2_exact : hsum (q11EdgeS003G000082F02LogY ^ 2) 2 4 = q11EdgeS003G000082F02LogH2 := by
  have hBridge1 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt2 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge6 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge8 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F02LogH2 = N3.frac (1308828189416326941793361471914314849685904668732888278456576877795869139744) (6445970111966729861471678459529539326470270535099267867125609907883676728595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F02LogH3 = N3.frac (50743958411411571281056651677848234180450931826445) (349410012385477672055780888656980842808186804363999) := rfl
  have hInt19 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (349410012385477672055780888656980842808186804363999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1289194022393345972294335691905907865294054107019853573425121981576735345719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77385240086297775233449 : Int) * (50743958411411571281056651677848234180450931826445 : Int) * (1289194022393345972294335691905907865294054107019853573425121981576735345719 : Int) = (3926833404596193899805156001681396878370112342606941006290979243826758805 : Int) * 3689631025716216722938281 * 349410012385477672055780888656980842808186804363999 := rfl
  have hBridge23 : ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH3) = N3.frac (3926833404596193899805156001681396878370112342606941006290979243826758805) (1289194022393345972294335691905907865294054107019853573425121981576735345719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1289194022393345972294335691905907865294054107019853573425121981576735345719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6445970111966729861471678459529539326470270535099267867125609907883676728595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1289194022393345972294335691905907865294054107019853573425121981576735345719 + (3926833404596193899805156001681396878370112342606941006290979243826758805 : Int) * 5) * (6445970111966729861471678459529539326470270535099267867125609907883676728595 : Int) = (1308828189416326941793361471914314849685904668732888278456576877795869139744 : Int) * 5 * 1289194022393345972294335691905907865294054107019853573425121981576735345719 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH3)) = N3.frac (1308828189416326941793361471914314849685904668732888278456576877795869139744) (6445970111966729861471678459529539326470270535099267867125609907883676728595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6445970111966729861471678459529539326470270535099267867125609907883676728595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6445970111966729861471678459529539326470270535099267867125609907883676728595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1308828189416326941793361471914314849685904668732888278456576877795869139744 : Int) * 6445970111966729861471678459529539326470270535099267867125609907883676728595 = (1308828189416326941793361471914314849685904668732888278456576877795869139744 : Int) * 6445970111966729861471678459529539326470270535099267867125609907883676728595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH3)) = q11EdgeS003G000082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F02LogY ^ 2) 2 3 q11EdgeS003G000082F02LogH3 q11EdgeS003G000082F02LogH2 q11EdgeS003G000082F02LogH3_exact hBridge32
theorem q11EdgeS003G000082F02LogH1_exact : hsum (q11EdgeS003G000082F02LogY ^ 2) 1 5 = q11EdgeS003G000082F02LogH1 := by
  have hBridge1 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt2 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge6 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge8 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F02LogH1 = N3.frac (8029034422320324166028855010375686262502182515743316584177655242202463656443412789627638674461712121) (23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F02LogH2 = N3.frac (1308828189416326941793361471914314849685904668732888278456576877795869139744) (6445970111966729861471678459529539326470270535099267867125609907883676728595) := rfl
  have hInt19 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6445970111966729861471678459529539326470270535099267867125609907883676728595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77385240086297775233449 : Int) * (1308828189416326941793361471914314849685904668732888278456576877795869139744 : Int) * (23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195 : Int) = (101283983669696881218597503651216227110156461841292964439634118032091058775322805055639124404097056 : Int) * 3689631025716216722938281 * 6445970111966729861471678459529539326470270535099267867125609907883676728595 := rfl
  have hBridge23 : ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH2) = N3.frac (101283983669696881218597503651216227110156461841292964439634118032091058775322805055639124404097056) (23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195 + (101283983669696881218597503651216227110156461841292964439634118032091058775322805055639124404097056 : Int) * 3) * (23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195 : Int) = (8029034422320324166028855010375686262502182515743316584177655242202463656443412789627638674461712121 : Int) * 3 * 23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH2)) = N3.frac (8029034422320324166028855010375686262502182515743316584177655242202463656443412789627638674461712121) (23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8029034422320324166028855010375686262502182515743316584177655242202463656443412789627638674461712121 : Int) * 23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195 = (8029034422320324166028855010375686262502182515743316584177655242202463656443412789627638674461712121 : Int) * 23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH2)) = q11EdgeS003G000082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F02LogY ^ 2) 1 4 q11EdgeS003G000082F02LogH2 q11EdgeS003G000082F02LogH1 q11EdgeS003G000082F02LogH2_exact hBridge32
theorem q11EdgeS003G000082F02LogH0_exact : hsum (q11EdgeS003G000082F02LogY ^ 2) 0 6 = q11EdgeS003G000082F02LogH0 := by
  have hBridge1 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt2 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge6 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge8 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F02LogH0 = N3.frac (88372750704174510465955895126209992137395968633437414234940510879470895347336489865041117735468222964350267463106421160345124) (87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F02LogH1 = N3.frac (8029034422320324166028855010375686262502182515743316584177655242202463656443412789627638674461712121) (23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195) := rfl
  have hInt19 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77385240086297775233449 : Int) * (8029034422320324166028855010375686262502182515743316584177655242202463656443412789627638674461712121 : Int) * (87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795 : Int) = (621328756432407450384967161566403101016728206373798198309990752007989144023999196850758204740968031730271739647243007935329 : Int) * 3689631025716216722938281 * 23783251315951881854430772520173410106176078161706070859214063372511117793004269953715998650172845195 := rfl
  have hBridge23 : ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH1) = N3.frac (621328756432407450384967161566403101016728206373798198309990752007989144023999196850758204740968031730271739647243007935329) (87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795 + (621328756432407450384967161566403101016728206373798198309990752007989144023999196850758204740968031730271739647243007935329 : Int) * 1) * (87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795 : Int) = (88372750704174510465955895126209992137395968633437414234940510879470895347336489865041117735468222964350267463106421160345124 : Int) * 1 * 87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH1)) = N3.frac (88372750704174510465955895126209992137395968633437414234940510879470895347336489865041117735468222964350267463106421160345124) (87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88372750704174510465955895126209992137395968633437414234940510879470895347336489865041117735468222964350267463106421160345124 : Int) * 87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795 = (88372750704174510465955895126209992137395968633437414234940510879470895347336489865041117735468222964350267463106421160345124 : Int) * 87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082F02LogY ^ 2) * q11EdgeS003G000082F02LogH1)) = q11EdgeS003G000082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F02LogY ^ 2) 0 5 q11EdgeS003G000082F02LogH1 q11EdgeS003G000082F02LogH0 q11EdgeS003G000082F02LogH1_exact hBridge32
theorem q11EdgeS003G000082F02LogP0_exact : (q11EdgeS003G000082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082F02LogP0 := by
  have hBridge1 : q11EdgeS003G000082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082F02LogP1_exact : (q11EdgeS003G000082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082F02LogP1 := by
  have hBridge1 : q11EdgeS003G000082F02LogP1 = N3.frac (77385240086297775233449) (3689631025716216722938281) := rfl
  have hBridge2 : q11EdgeS003G000082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt4 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge8 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge10 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (77385240086297775233449 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1 * 3689631025716216722938281 := rfl
  have hBridge15 : (q11EdgeS003G000082F02LogP0 * (q11EdgeS003G000082F02LogY ^ 2)) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77385240086297775233449 : Int) * 3689631025716216722938281 = (77385240086297775233449 : Int) * 3689631025716216722938281 := rfl
  have hBridge19 : (q11EdgeS003G000082F02LogP0 * (q11EdgeS003G000082F02LogY ^ 2)) = q11EdgeS003G000082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F02LogY ^ 2) 0 q11EdgeS003G000082F02LogP0 q11EdgeS003G000082F02LogP1 q11EdgeS003G000082F02LogP0_exact hBridge19
theorem q11EdgeS003G000082F02LogP2_exact : (q11EdgeS003G000082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082F02LogP2 := by
  have hBridge1 : q11EdgeS003G000082F02LogP2 = N3.frac (5988475383213948103260319795762883606448435601) (13613377105927701508666787869752500369150135234961) := rfl
  have hBridge2 : q11EdgeS003G000082F02LogP1 = N3.frac (77385240086297775233449) (3689631025716216722938281) := rfl
  have hBridge3 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt4 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge8 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge10 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge9.trans hBridge8
  have hInt11 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13613377105927701508666787869752500369150135234961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77385240086297775233449 : Int) * (77385240086297775233449 : Int) * (13613377105927701508666787869752500369150135234961 : Int) = (5988475383213948103260319795762883606448435601 : Int) * 3689631025716216722938281 * 3689631025716216722938281 := rfl
  have hBridge15 : (q11EdgeS003G000082F02LogP1 * (q11EdgeS003G000082F02LogY ^ 2)) = N3.frac (5988475383213948103260319795762883606448435601) (13613377105927701508666787869752500369150135234961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13613377105927701508666787869752500369150135234961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13613377105927701508666787869752500369150135234961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5988475383213948103260319795762883606448435601 : Int) * 13613377105927701508666787869752500369150135234961 = (5988475383213948103260319795762883606448435601 : Int) * 13613377105927701508666787869752500369150135234961 := rfl
  have hBridge19 : (q11EdgeS003G000082F02LogP1 * (q11EdgeS003G000082F02LogY ^ 2)) = q11EdgeS003G000082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F02LogY ^ 2) 1 q11EdgeS003G000082F02LogP1 q11EdgeS003G000082F02LogP2 q11EdgeS003G000082F02LogP1_exact hBridge19
theorem q11EdgeS003G000082F02LogP3_exact : (q11EdgeS003G000082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082F02LogP3 := by
  have hBridge1 : q11EdgeS003G000082F02LogP3 = N3.frac (463419605280895447929984289884610545897887415429454299638868617617849) (50228338534805687232246845139191215530937173000773515847732025256236442041) := rfl
  have hBridge2 : q11EdgeS003G000082F02LogP2 = N3.frac (5988475383213948103260319795762883606448435601) (13613377105927701508666787869752500369150135234961) := rfl
  have hBridge3 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt4 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge8 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge10 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge9.trans hBridge8
  have hInt11 : (13613377105927701508666787869752500369150135234961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50228338534805687232246845139191215530937173000773515847732025256236442041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5988475383213948103260319795762883606448435601 : Int) * (77385240086297775233449 : Int) * (50228338534805687232246845139191215530937173000773515847732025256236442041 : Int) = (463419605280895447929984289884610545897887415429454299638868617617849 : Int) * 13613377105927701508666787869752500369150135234961 * 3689631025716216722938281 := rfl
  have hBridge15 : (q11EdgeS003G000082F02LogP2 * (q11EdgeS003G000082F02LogY ^ 2)) = N3.frac (463419605280895447929984289884610545897887415429454299638868617617849) (50228338534805687232246845139191215530937173000773515847732025256236442041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50228338534805687232246845139191215530937173000773515847732025256236442041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50228338534805687232246845139191215530937173000773515847732025256236442041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (463419605280895447929984289884610545897887415429454299638868617617849 : Int) * 50228338534805687232246845139191215530937173000773515847732025256236442041 = (463419605280895447929984289884610545897887415429454299638868617617849 : Int) * 50228338534805687232246845139191215530937173000773515847732025256236442041 := rfl
  have hBridge19 : (q11EdgeS003G000082F02LogP2 * (q11EdgeS003G000082F02LogY ^ 2)) = q11EdgeS003G000082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F02LogY ^ 2) 2 q11EdgeS003G000082F02LogP2 q11EdgeS003G000082F02LogP3 q11EdgeS003G000082F02LogP2_exact hBridge19
theorem q11EdgeS003G000082F02LogP4_exact : (q11EdgeS003G000082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082F02LogP4 := by
  have hBridge1 : q11EdgeS003G000082F02LogP4 = N3.frac (35861837415359442588273708066155920826642832477783532527964256070433815162900408900244231201) (185324036228196481982577448209143455372800609052255097604265428876710008776656648989994794676671521) := rfl
  have hBridge2 : q11EdgeS003G000082F02LogP3 = N3.frac (463419605280895447929984289884610545897887415429454299638868617617849) (50228338534805687232246845139191215530937173000773515847732025256236442041) := rfl
  have hBridge3 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt4 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge8 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge10 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge9.trans hBridge8
  have hInt11 : (50228338534805687232246845139191215530937173000773515847732025256236442041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185324036228196481982577448209143455372800609052255097604265428876710008776656648989994794676671521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (463419605280895447929984289884610545897887415429454299638868617617849 : Int) * (77385240086297775233449 : Int) * (185324036228196481982577448209143455372800609052255097604265428876710008776656648989994794676671521 : Int) = (35861837415359442588273708066155920826642832477783532527964256070433815162900408900244231201 : Int) * 50228338534805687232246845139191215530937173000773515847732025256236442041 * 3689631025716216722938281 := rfl
  have hBridge15 : (q11EdgeS003G000082F02LogP3 * (q11EdgeS003G000082F02LogY ^ 2)) = N3.frac (35861837415359442588273708066155920826642832477783532527964256070433815162900408900244231201) (185324036228196481982577448209143455372800609052255097604265428876710008776656648989994794676671521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185324036228196481982577448209143455372800609052255097604265428876710008776656648989994794676671521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185324036228196481982577448209143455372800609052255097604265428876710008776656648989994794676671521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35861837415359442588273708066155920826642832477783532527964256070433815162900408900244231201 : Int) * 185324036228196481982577448209143455372800609052255097604265428876710008776656648989994794676671521 = (35861837415359442588273708066155920826642832477783532527964256070433815162900408900244231201 : Int) * 185324036228196481982577448209143455372800609052255097604265428876710008776656648989994794676671521 := rfl
  have hBridge19 : (q11EdgeS003G000082F02LogP3 * (q11EdgeS003G000082F02LogY ^ 2)) = q11EdgeS003G000082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F02LogY ^ 2) 3 q11EdgeS003G000082F02LogP3 q11EdgeS003G000082F02LogP4 q11EdgeS003G000082F02LogP3_exact hBridge19
theorem q11EdgeS003G000082F02LogP5_exact : (q11EdgeS003G000082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082F02LogP5 := by
  have hBridge1 : q11EdgeS003G000082F02LogP5 = N3.frac (2775176898323366935688962887775920420489471630324544056313719055341506154026096387549807440750084906584993304642249) (683777313878509893627825412711508485997760315016080124960757299694516152233603823388496308031640947526909057585396193395401) := rfl
  have hBridge2 : q11EdgeS003G000082F02LogP4 = N3.frac (35861837415359442588273708066155920826642832477783532527964256070433815162900408900244231201) (185324036228196481982577448209143455372800609052255097604265428876710008776656648989994794676671521) := rfl
  have hBridge3 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt4 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge8 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge10 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge9.trans hBridge8
  have hInt11 : (185324036228196481982577448209143455372800609052255097604265428876710008776656648989994794676671521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (683777313878509893627825412711508485997760315016080124960757299694516152233603823388496308031640947526909057585396193395401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35861837415359442588273708066155920826642832477783532527964256070433815162900408900244231201 : Int) * (77385240086297775233449 : Int) * (683777313878509893627825412711508485997760315016080124960757299694516152233603823388496308031640947526909057585396193395401 : Int) = (2775176898323366935688962887775920420489471630324544056313719055341506154026096387549807440750084906584993304642249 : Int) * 185324036228196481982577448209143455372800609052255097604265428876710008776656648989994794676671521 * 3689631025716216722938281 := rfl
  have hBridge15 : (q11EdgeS003G000082F02LogP4 * (q11EdgeS003G000082F02LogY ^ 2)) = N3.frac (2775176898323366935688962887775920420489471630324544056313719055341506154026096387549807440750084906584993304642249) (683777313878509893627825412711508485997760315016080124960757299694516152233603823388496308031640947526909057585396193395401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (683777313878509893627825412711508485997760315016080124960757299694516152233603823388496308031640947526909057585396193395401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (683777313878509893627825412711508485997760315016080124960757299694516152233603823388496308031640947526909057585396193395401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2775176898323366935688962887775920420489471630324544056313719055341506154026096387549807440750084906584993304642249 : Int) * 683777313878509893627825412711508485997760315016080124960757299694516152233603823388496308031640947526909057585396193395401 = (2775176898323366935688962887775920420489471630324544056313719055341506154026096387549807440750084906584993304642249 : Int) * 683777313878509893627825412711508485997760315016080124960757299694516152233603823388496308031640947526909057585396193395401 := rfl
  have hBridge19 : (q11EdgeS003G000082F02LogP4 * (q11EdgeS003G000082F02LogY ^ 2)) = q11EdgeS003G000082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F02LogY ^ 2) 4 q11EdgeS003G000082F02LogP4 q11EdgeS003G000082F02LogP5 q11EdgeS003G000082F02LogP4_exact hBridge19
theorem q11EdgeS003G000082F02LogP6_exact : (q11EdgeS003G000082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082F02LogP6 := by
  have hBridge1 : q11EdgeS003G000082F02LogP6 = N3.frac (214757730558700940130925027216849945002768007639562778553888006967158877544241681205353541088555359908748943013167894942643361671403386801) (2522885991967045931264281170125743031071657934377968288854055870970456465197809994176291624679372908915986537335522293970989076081240279830752245681) := rfl
  have hBridge2 : q11EdgeS003G000082F02LogP5 = N3.frac (2775176898323366935688962887775920420489471630324544056313719055341506154026096387549807440750084906584993304642249) (683777313878509893627825412711508485997760315016080124960757299694516152233603823388496308031640947526909057585396193395401) := rfl
  have hBridge3 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hInt4 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge8 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge10 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge9.trans hBridge8
  have hInt11 : (683777313878509893627825412711508485997760315016080124960757299694516152233603823388496308031640947526909057585396193395401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2522885991967045931264281170125743031071657934377968288854055870970456465197809994176291624679372908915986537335522293970989076081240279830752245681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2775176898323366935688962887775920420489471630324544056313719055341506154026096387549807440750084906584993304642249 : Int) * (77385240086297775233449 : Int) * (2522885991967045931264281170125743031071657934377968288854055870970456465197809994176291624679372908915986537335522293970989076081240279830752245681 : Int) = (214757730558700940130925027216849945002768007639562778553888006967158877544241681205353541088555359908748943013167894942643361671403386801 : Int) * 683777313878509893627825412711508485997760315016080124960757299694516152233603823388496308031640947526909057585396193395401 * 3689631025716216722938281 := rfl
  have hBridge15 : (q11EdgeS003G000082F02LogP5 * (q11EdgeS003G000082F02LogY ^ 2)) = N3.frac (214757730558700940130925027216849945002768007639562778553888006967158877544241681205353541088555359908748943013167894942643361671403386801) (2522885991967045931264281170125743031071657934377968288854055870970456465197809994176291624679372908915986537335522293970989076081240279830752245681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2522885991967045931264281170125743031071657934377968288854055870970456465197809994176291624679372908915986537335522293970989076081240279830752245681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2522885991967045931264281170125743031071657934377968288854055870970456465197809994176291624679372908915986537335522293970989076081240279830752245681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214757730558700940130925027216849945002768007639562778553888006967158877544241681205353541088555359908748943013167894942643361671403386801 : Int) * 2522885991967045931264281170125743031071657934377968288854055870970456465197809994176291624679372908915986537335522293970989076081240279830752245681 = (214757730558700940130925027216849945002768007639562778553888006967158877544241681205353541088555359908748943013167894942643361671403386801 : Int) * 2522885991967045931264281170125743031071657934377968288854055870970456465197809994176291624679372908915986537335522293970989076081240279830752245681 := rfl
  have hBridge19 : (q11EdgeS003G000082F02LogP5 * (q11EdgeS003G000082F02LogY ^ 2)) = q11EdgeS003G000082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F02LogY ^ 2) 5 q11EdgeS003G000082F02LogP5 q11EdgeS003G000082F02LogP6 q11EdgeS003G000082F02LogP5_exact hBridge19
def q11EdgeS003G000082F02LogPositive : QI := ⟨((1744946398661 : Rat) / 549755813888), ((872473199345 : Rat) / 274877906944)⟩
theorem q11EdgeS003G000082F02LogPositive_exact : logPos q11EdgeS003G000082F02LogArgument q11EdgeS003G000082F02LogK = q11EdgeS003G000082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082F02LogArgument q11EdgeS003G000082F02LogK q11EdgeS003G000082F02LogDown q11EdgeS003G000082F02LogUp q11EdgeS003G000082F02LogY q11EdgeS003G000082F02LogH0 q11EdgeS003G000082F02LogP6 q11EdgeS003G000082F02LogPositive
    q11EdgeS003G000082F02LogDown_exact q11EdgeS003G000082F02LogUp_exact q11EdgeS003G000082F02LogY_exact q11EdgeS003G000082F02LogH0_exact q11EdgeS003G000082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F02LogDown = N3.frac (821329600883) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082F02LogUp = N3.frac (205332400221) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G000082F02LogY = N3.frac (-278182026893) (1920841228659) := rfl
  have hBridge7 : q11EdgeS003G000082F02LogH0 = N3.frac (88372750704174510465955895126209992137395968633437414234940510879470895347336489865041117735468222964350267463106421160345124) (87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795) := rfl
  have hBridge8 : q11EdgeS003G000082F02LogP6 = N3.frac (214757730558700940130925027216849945002768007639562778553888006967158877544241681205353541088555359908748943013167894942643361671403386801) (2522885991967045931264281170125743031071657934377968288854055870970456465197809994176291624679372908915986537335522293970989076081240279830752245681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (821329600883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821329600882 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1920841228659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1920841228658 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-278182026893 : Int) * 1 < (0 : Int) * 1920841228659 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278182026892 rfl
  have hBridge16 : q11EdgeS003G000082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G000082F02LogY) = N3.frac (278182026893) (1920841228659) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-278182026893) (1920841228659))
  have hInt18 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-278182026893 : Int) * (88372750704174510465955895126209992137395968633437414234940510879470895347336489865041117735468222964350267463106421160345124 : Int) * (168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905 : Int) = (-24583710912997058357805652778951235661930403897376671225736602217728131691123547999557090154438800460615806283693613336548111549729419732 : Int) * 1920841228659 * 87751421947742103015570927964643589036379240427063616036630520127462906203312490668190359530727254932619995723459178152409795 := rfl
  have hBridge22 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogH0) = N3.frac (-24583710912997058357805652778951235661930403897376671225736602217728131691123547999557090154438800460615806283693613336548111549729419732) (168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24583710912997058357805652778951235661930403897376671225736602217728131691123547999557090154438800460615806283693613336548111549729419732 : Int) * (168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905 : Int) = (-49167421825994116715611305557902471323860807794753342451473204435456263382247095999114180308877600921231612567387226673096223099458839464 : Int) * 1 * 168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogH0)) = N3.frac (-49167421825994116715611305557902471323860807794753342451473204435456263382247095999114180308877600921231612567387226673096223099458839464) (168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2522885991967045931264281170125743031071657934377968288854055870970456465197809994176291624679372908915986537335522293970989076081240279830752245681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4846063428576560510848368704064770449328990240142742602862564494330323967300631422689617638997417945295822476182667619276720845001356808010703120166115466171779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (278182026893 : Int) * (214757730558700940130925027216849945002768007639562778553888006967158877544241681205353541088555359908748943013167894942643361671403386801 : Int) * (4846063428576560510848368704064770449328990240142742602862564494330323967300631422689617638997417945295822476182667619276720845001356808010703120166115466171779 : Int) = (59741740777760192842645368862204508343505580860628882314439477203848362240815933158359191422669287624654892491274395804058614328982262376127063239293 : Int) * 1920841228659 * 2522885991967045931264281170125743031071657934377968288854055870970456465197809994176291624679372908915986537335522293970989076081240279830752245681 := rfl
  have hBridge32 : ((-q11EdgeS003G000082F02LogY) * q11EdgeS003G000082F02LogP6) = N3.frac (59741740777760192842645368862204508343505580860628882314439477203848362240815933158359191422669287624654892491274395804058614328982262376127063239293) (4846063428576560510848368704064770449328990240142742602862564494330323967300631422689617638997417945295822476182667619276720845001356808010703120166115466171779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1920841228659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-278182026893 : Int) * (-278182026893 : Int) * (3689631025716216722938281 : Int) = (77385240086297775233449 : Int) * 1920841228659 * 1920841228659 := rfl
  have hBridge37 : (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) = N3.frac (77385240086297775233449) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G000082F02LogY ^ 2) = (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogY) := pow_two q11EdgeS003G000082F02LogY
  have hBridge39 : (q11EdgeS003G000082F02LogY ^ 2) = N3.frac (77385240086297775233449) (3689631025716216722938281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3689631025716216722938281 - (77385240086297775233449 : Int) * 1) * (3689631025716216722938281 : Int) = (3612245785629918947704832 : Int) * 1 * 3689631025716216722938281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G000082F02LogY ^ 2)) = N3.frac (3612245785629918947704832) (3689631025716216722938281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4846063428576560510848368704064770449328990240142742602862564494330323967300631422689617638997417945295822476182667619276720845001356808010703120166115466171779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3689631025716216722938281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4744423514102720059669736362891089617980072885855961686043897605618467889176667399207528640996565468687679801587693465066331458954551772978481504378207221055488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3612245785629918947704832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (59741740777760192842645368862204508343505580860628882314439477203848362240815933158359191422669287624654892491274395804058614328982262376127063239293 : Int) * 3689631025716216722938281 * (4744423514102720059669736362891089617980072885855961686043897605618467889176667399207528640996565468687679801587693465066331458954551772978481504378207221055488 : Int) = (59741740777760192842645368862204508343505580860628882314439477203848362240815933158359191422669287624654892491274395804058614328982262376127063239293 : Int) * 4846063428576560510848368704064770449328990240142742602862564494330323967300631422689617638997417945295822476182667619276720845001356808010703120166115466171779 * (3612245785629918947704832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G000082F02LogY) * q11EdgeS003G000082F02LogP6) / ((1 : Rat) - (q11EdgeS003G000082F02LogY ^ 2))) = N3.frac (59741740777760192842645368862204508343505580860628882314439477203848362240815933158359191422669287624654892491274395804058614328982262376127063239293) (4744423514102720059669736362891089617980072885855961686043897605618467889176667399207528640996565468687679801587693465066331458954551772978481504378207221055488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4744423514102720059669736362891089617980072885855961686043897605618467889176667399207528640996565468687679801587693465066331458954551772978481504378207221055488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2372211757051360029834868181445544808990036442927980843021948802809233944588333699603764320498282734343839900793846732533165729477275886489240752189103610527744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (59741740777760192842645368862204508343505580860628882314439477203848362240815933158359191422669287624654892491274395804058614328982262376127063239293 : Int) * (2372211757051360029834868181445544808990036442927980843021948802809233944588333699603764320498282734343839900793846732533165729477275886489240752189103610527744 : Int) = (59741740777760192842645368862204508343505580860628882314439477203848362240815933158359191422669287624654892491274395804058614328982262376127063239293 : Int) * 1 * 4744423514102720059669736362891089617980072885855961686043897605618467889176667399207528640996565468687679801587693465066331458954551772978481504378207221055488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G000082F02LogY) * q11EdgeS003G000082F02LogP6) / ((1 : Rat) - (q11EdgeS003G000082F02LogY ^ 2)))) = N3.frac (59741740777760192842645368862204508343505580860628882314439477203848362240815933158359191422669287624654892491274395804058614328982262376127063239293) (2372211757051360029834868181445544808990036442927980843021948802809233944588333699603764320498282734343839900793846732533165729477275886489240752189103610527744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G000082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G000082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G000082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G000082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((205332400221 : Int) * 1099511627776 - (821329600883 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G000082F02LogUp - q11EdgeS003G000082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (821329600883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (821329600883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (821329600883 : Int) = (1 : Int) * 1099511627776 * (821329600883 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G000082F02LogUp - q11EdgeS003G000082F02LogDown) / q11EdgeS003G000082F02LogDown) = N3.frac (1) (821329600883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2372211757051360029834868181445544808990036442927980843021948802809233944588333699603764320498282734343839900793846732533165729477275886489240752189103610527744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-49167421825994116715611305557902471323860807794753342451473204435456263382247095999114180308877600921231612567387226673096223099458839464 : Int) * 2372211757051360029834868181445544808990036442927980843021948802809233944588333699603764320498282734343839900793846732533165729477275886489240752189103610527744 - (59741740777760192842645368862204508343505580860628882314439477203848362240815933158359191422669287624654892491274395804058614328982262376127063239293 : Int) * 168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905) * (83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040 : Int) = (-24218838040441289403415441161769724202712588637564220385636855641520042523656558615825169450398800959177284416629212494940802004056177201936961653797542278614807 : Int) * 168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905 * 2372211757051360029834868181445544808990036442927980843021948802809233944588333699603764320498282734343839900793846732533165729477275886489240752189103610527744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082F02LogY) * q11EdgeS003G000082F02LogP6) / ((1 : Rat) - (q11EdgeS003G000082F02LogY ^ 2))))) = N3.frac (-24218838040441289403415441161769724202712588637564220385636855641520042523656558615825169450398800959177284416629212494940802004056177201936961653797542278614807) (83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G000082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1583622198043777485737235762607461324971223363923632230868686830488647233211358632776865982388303674736679010921185219548431406625836487333744551212666060800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24218838040441289403415441161769724202712588637564220385636855641520042523656558615825169450398800959177284416629212494940802004056177201936961653797542278614807 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040) * (1583622198043777485737235762607461324971223363923632230868686830488647233211358632776865982388303674736679010921185219548431406625836487333744551212666060800000000000000000000 : Int) = (5026478631983507913069748276367200038061909255470850978257766376443476581380338930279247921820450337352872293318341058865004606677138790027379596428025459858327039043067125893 : Int) * 83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082F02LogY) * q11EdgeS003G000082F02LogP6) / ((1 : Rat) - (q11EdgeS003G000082F02LogY ^ 2))))) + ((q11EdgeS003G000082F02LogK : Rat) * L2.lo)) = N3.frac (5026478631983507913069748276367200038061909255470850978257766376443476581380338930279247921820450337352872293318341058865004606677138790027379596428025459858327039043067125893) (1583622198043777485737235762607461324971223363923632230868686830488647233211358632776865982388303674736679010921185219548431406625836487333744551212666060800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2372211757051360029834868181445544808990036442927980843021948802809233944588333699603764320498282734343839900793846732533165729477275886489240752189103610527744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-49167421825994116715611305557902471323860807794753342451473204435456263382247095999114180308877600921231612567387226673096223099458839464 : Int) * 2372211757051360029834868181445544808990036442927980843021948802809233944588333699603764320498282734343839900793846732533165729477275886489240752189103610527744 + (59741740777760192842645368862204508343505580860628882314439477203848362240815933158359191422669287624654892491274395804058614328982262376127063239293 : Int) * 168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905) * (83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040 : Int) = (-24218838036259367548972227662784548382358273053518829725392833879509279119387173258968054129313657559590434282903370020551594297772074198908203287468647851864297 : Int) * 168556549150675280047293810279966773675666162030602040103356784232054078040017637430808242089101091028592110843400653351905200189466314905 * 2372211757051360029834868181445544808990036442927980843021948802809233944588333699603764320498282734343839900793846732533165729477275886489240752189103610527744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F02LogY) * q11EdgeS003G000082F02LogP6) / ((1 : Rat) - (q11EdgeS003G000082F02LogY ^ 2))))) = N3.frac (-24218838036259367548972227662784548382358273053518829725392833879509279119387173258968054129313657559590434282903370020551594297772074198908203287468647851864297) (83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (821329600883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24218838036259367548972227662784548382358273053518829725392833879509279119387173258968054129313657559590434282903370020551594297772074198908203287468647851864297 : Int) * 821329600883 + (1 : Int) * 83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040) * (83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040 : Int) = (-24218838036158278520392792575082145834210279095551196986213508526069656438052984937443414823023131510410049947216752823123787421811549545883934604826875073245417 : Int) * 83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040 * 821329600883 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F02LogY) * q11EdgeS003G000082F02LogP6) / ((1 : Rat) - (q11EdgeS003G000082F02LogY ^ 2))))) + ((q11EdgeS003G000082F02LogUp - q11EdgeS003G000082F02LogDown) / q11EdgeS003G000082F02LogDown)) = N3.frac (-24218838036158278520392792575082145834210279095551196986213508526069656438052984937443414823023131510410049947216752823123787421811549545883934604826875073245417) (83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G000082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1583622198043777485737235762607461324971223363923632230868686830488647233211358632776865982388303674736679010921185219548431406625836487333744551212666060800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24218838036158278520392792575082145834210279095551196986213508526069656438052984937443414823023131510410049947216752823123787421811549545883934604826875073245417 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040) * (1583622198043777485737235762607461324971223363923632230868686830488647233211358632776865982388303674736679010921185219548431406625836487333744551212666060800000000000000000000 : Int) = (5026478632065199862598209458850330805382988728465960416982219415478563837490194862874946670746205415596087725018087365290617753742941380097080429779717478090768123554501549947 : Int) * 83027411496797601044220386350594068314651275502479329505768208098323188060591679486131751217439895702034396527784635638660800531704656027123426326618626368471040 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F02LogY) * q11EdgeS003G000082F02LogP6) / ((1 : Rat) - (q11EdgeS003G000082F02LogY ^ 2))))) + ((q11EdgeS003G000082F02LogUp - q11EdgeS003G000082F02LogDown) / q11EdgeS003G000082F02LogDown)) + ((q11EdgeS003G000082F02LogK : Rat) * L2.hi)) = N3.frac (5026478632065199862598209458850330805382988728465960416982219415478563837490194862874946670746205415596087725018087365290617753742941380097080429779717478090768123554501549947) (1583622198043777485737235762607461324971223363923632230868686830488647233211358632776865982388303674736679010921185219548431406625836487333744551212666060800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1583622198043777485737235762607461324971223363923632230868686830488647233211358632776865982388303674736679010921185219548431406625836487333744551212666060800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3489892797322 : Int) * 1583622198043777485737235762607461324971223363923632230868686830488647233211358632776865982388303674736679010921185219548431406625836487333744551212666060800000000000000000000 ≤ (5026478631983507913069748276367200038061909255470850978257766376443476581380338930279247921820450337352872293318341058865004606677138790027379596428025459858327039043067125893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1255555170649959349099293712107805069227888655037892166480988774388109988108276828447841787024214955360032267040650802639765329939022439881582351637579868797040958246347603968 rfl
  have hInt115 : (5026478631983507913069748276367200038061909255470850978257766376443476581380338930279247921820450337352872293318341058865004606677138790027379596428025459858327039043067125893 : Int) * 1099511627776 < ((3489892797322 : Int)+1) * 1583622198043777485737235762607461324971223363923632230868686830488647233211358632776865982388303674736679010921185219548431406625836487333744551212666060800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328067027393818136637942050499656255743334708885740064387698056100537245103081804329024195364088719376646743880534416908666076686814047452162199575086192002959041753652396031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082F02LogY) * q11EdgeS003G000082F02LogP6) / ((1 : Rat) - (q11EdgeS003G000082F02LogY ^ 2))))) + ((q11EdgeS003G000082F02LogK : Rat) * L2.lo))) = N3.frac (3489892797322) 1099511627776 := root129_rdn_cert (3489892797322 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1583622198043777485737235762607461324971223363923632230868686830488647233211358632776865982388303674736679010921185219548431406625836487333744551212666060800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3489892797380 : Int)-1) * 1583622198043777485737235762607461324971223363923632230868686830488647233211358632776865982388303674736679010921185219548431406625836487333744551212666060800000000000000000000 < (5026478632065199862598209458850330805382988728465960416982219415478563837490194862874946670746205415596087725018087365290617753742941380097080429779717478090768123554501549947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810338284387833054533742881350507736181169970575945091704696780076315620208103087650178239986947231799940508802692877565859143679959237720743783093581564383086234540936527871 rfl
  have hInt119 : (5026478632065199862598209458850330805382988728465960416982219415478563837490194862874946670746205415596087725018087365290617753742941380097080429779717478090768123554501549947 : Int) * 1099511627776 ≤ (3489892797380 : Int) * 1583622198043777485737235762607461324971223363923632230868686830488647233211358632776865982388303674736679010921185219548431406625836487333744551212666060800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 773283913655944431203492881256953588790053393347687139163990050412331613003255545126687742401356442936738502118492341982572262945877249613000768119084496416913765459063472128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F02LogY) * q11EdgeS003G000082F02LogP6) / ((1 : Rat) - (q11EdgeS003G000082F02LogY ^ 2))))) + ((q11EdgeS003G000082F02LogUp - q11EdgeS003G000082F02LogDown) / q11EdgeS003G000082F02LogDown)) + ((q11EdgeS003G000082F02LogK : Rat) * L2.hi))) = N3.frac (3489892797380) 1099511627776 := root129_rup_cert (3489892797380 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G000082F02LogPositive.lo = N3.frac (1744946398661) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G000082F02LogPositive.hi = N3.frac (872473199345) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3489892797322 : Int) * 549755813888 = (1744946398661 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082F02LogY) * q11EdgeS003G000082F02LogP6) / ((1 : Rat) - (q11EdgeS003G000082F02LogY ^ 2))))) + ((q11EdgeS003G000082F02LogK : Rat) * L2.lo))) = q11EdgeS003G000082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3489892797380 : Int) * 274877906944 = (872473199345 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G000082F02LogY * q11EdgeS003G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F02LogY) * q11EdgeS003G000082F02LogP6) / ((1 : Rat) - (q11EdgeS003G000082F02LogY ^ 2))))) + ((q11EdgeS003G000082F02LogUp - q11EdgeS003G000082F02LogDown) / q11EdgeS003G000082F02LogDown)) + ((q11EdgeS003G000082F02LogK : Rat) * L2.hi))) = q11EdgeS003G000082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G000082F02LogValue : QI := ⟨((1744946398661 : Rat) / 549755813888), ((872473199345 : Rat) / 274877906944)⟩
theorem q11EdgeS003G000082F02LogValue_exact : logI q11EdgeS003G000082F02LogArgument = q11EdgeS003G000082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082F02LogArgument q11EdgeS003G000082F02LogK q11EdgeS003G000082F02LogPositive q11EdgeS003G000082F02LogValue q11EdgeS003G000082F02LogK_exact q11EdgeS003G000082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F02LogArgument = N3.frac (607907656452091814708716848906723956422653401) (25431383460590469848806464288075360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt7 : (0 : Int) * 25431383460590469848806464288075360025000000 < (607907656452091814708716848906723956422653401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607907656452091814708716848906723956422653400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082F02LogPositive.lo = N3.frac (1744946398661) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G000082F02LogPositive.hi = N3.frac (872473199345) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G000082F02LogValue.lo = N3.frac (1744946398661) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G000082F02LogValue.hi = N3.frac (872473199345) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1744946398661 : Int) * 549755813888 = (1744946398661 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G000082F02LogPositive.lo = q11EdgeS003G000082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (872473199345 : Int) * 274877906944 = (872473199345 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G000082F02LogPositive.hi = q11EdgeS003G000082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082F02AtanMagnitude : Rat := ((24632932939806590024549 : Rat) / 1061259268550000000000)
def q11EdgeS003G000082F02AtanReduced : Rat := ((1061259268550000000000 : Rat) / 24632932939806590024549)
def q11EdgeS003G000082F02AtanRatio : Rat := ((1061259268550000000000 : Rat) / 24632932939806590024549)
def q11EdgeS003G000082F02AtanDown : Rat := ((11842549451 : Rat) / 274877906944)
def q11EdgeS003G000082F02AtanUp : Rat := ((47370197805 : Rat) / 1099511627776)
def q11EdgeS003G000082F02AtanIndex : Nat := 0
theorem q11EdgeS003G000082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082F02AtanArgument = q11EdgeS003G000082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082F02AtanArgument = N3.frac (24632932939806590024549) (1061259268550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (0 : Int) * 1061259268550000000000 ≤ (24632932939806590024549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24632932939806590024549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082F02AtanMagnitude = N3.frac (24632932939806590024549) (1061259268550000000000) := rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24632932939806590024549 : Int) * 1061259268550000000000 = (24632932939806590024549 : Int) * 1061259268550000000000 := rfl
  have hBridge11 : q11EdgeS003G000082F02AtanArgument = q11EdgeS003G000082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082F02AtanMagnitude = q11EdgeS003G000082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G000082F02AtanMagnitude = N3.frac (24632932939806590024549) (1061259268550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (1 : Int) * 1061259268550000000000 < (24632932939806590024549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23571673671256590024548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24632932939806590024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24632932939806590024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1061259268550000000000 * (24632932939806590024549 : Int) = (1061259268550000000000 : Int) * 1 * (24632932939806590024549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082F02AtanMagnitude) = N3.frac (1061259268550000000000) (24632932939806590024549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082F02AtanReduced = N3.frac (1061259268550000000000) (24632932939806590024549) := rfl
  have hInt14 : (24632932939806590024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24632932939806590024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1061259268550000000000 : Int) * 24632932939806590024549 = (1061259268550000000000 : Int) * 24632932939806590024549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082F02AtanMagnitude) = q11EdgeS003G000082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082F02AtanIndex_exact : atIdx q11EdgeS003G000082F02AtanReduced = q11EdgeS003G000082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G000082F02AtanReduced = N3.frac (1061259268550000000000) (24632932939806590024549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24632932939806590024549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24632932939806590024548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1061259268550000000000 : Int) * 8 < (1 : Int) * 24632932939806590024549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16142858791406590024548 rfl
  have hBridge13 : q11EdgeS003G000082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G000082F02AtanIndex]
theorem q11EdgeS003G000082F02AtanRatio_exact : (q11EdgeS003G000082F02AtanReduced - (q11EdgeS003G000082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082F02AtanReduced * ((q11EdgeS003G000082F02AtanIndex : Rat) / 4)) = q11EdgeS003G000082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G000082F02AtanReduced = N3.frac (1061259268550000000000) (24632932939806590024549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G000082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G000082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G000082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24632932939806590024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24632932939806590024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1061259268550000000000 : Int) * 1 - (0 : Int) * 24632932939806590024549) * (24632932939806590024549 : Int) = (1061259268550000000000 : Int) * 24632932939806590024549 * 1 := rfl
  have hBridge16 : (q11EdgeS003G000082F02AtanReduced - ((q11EdgeS003G000082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1061259268550000000000) (24632932939806590024549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24632932939806590024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061259268550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24632932939806590024549 * 1 := rfl
  have hBridge22 : (q11EdgeS003G000082F02AtanReduced * ((q11EdgeS003G000082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082F02AtanReduced * ((q11EdgeS003G000082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24632932939806590024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24632932939806590024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1061259268550000000000 : Int) * 1 * (24632932939806590024549 : Int) = (1061259268550000000000 : Int) * 24632932939806590024549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082F02AtanReduced - ((q11EdgeS003G000082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082F02AtanReduced * ((q11EdgeS003G000082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1061259268550000000000) (24632932939806590024549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082F02AtanRatio = N3.frac (1061259268550000000000) (24632932939806590024549) := rfl
  have hInt35 : (24632932939806590024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24632932939806590024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1061259268550000000000 : Int) * 24632932939806590024549 = (1061259268550000000000 : Int) * 24632932939806590024549 := rfl
  have hBridge38 : ((q11EdgeS003G000082F02AtanReduced - ((q11EdgeS003G000082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082F02AtanReduced * ((q11EdgeS003G000082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082F02AtanDown_exact : rdn q11EdgeS003G000082F02AtanRatio = q11EdgeS003G000082F02AtanDown := by
  have hBridge1 : q11EdgeS003G000082F02AtanRatio = N3.frac (1061259268550000000000) (24632932939806590024549) := rfl
  have hInt2 : 0 < (24632932939806590024549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47370197804 : Int) * 24632932939806590024549 ≤ (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4472228279180654109604 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 < ((47370197804 : Int)+1) * 24632932939806590024549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20160704660625935914944 rfl
  have hBridge5 : (rdn q11EdgeS003G000082F02AtanRatio) = N3.frac (47370197804) 1099511627776 := root129_rdn_cert (47370197804 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47370197804 : Int) * 274877906944 = (11842549451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082F02AtanRatio) = q11EdgeS003G000082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082F02AtanUp_exact : rup q11EdgeS003G000082F02AtanRatio = q11EdgeS003G000082F02AtanUp := by
  have hBridge1 : q11EdgeS003G000082F02AtanRatio = N3.frac (1061259268550000000000) (24632932939806590024549) := rfl
  have hInt2 : 0 < (24632932939806590024549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47370197805 : Int)-1) * 24632932939806590024549 < (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4472228279180654109603 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 ≤ (47370197805 : Int) * 24632932939806590024549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20160704660625935914945 rfl
  have hBridge5 : (rup q11EdgeS003G000082F02AtanRatio) = N3.frac (47370197805) 1099511627776 := root129_rup_cert (47370197805 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082F02AtanUp = N3.frac (47370197805) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47370197805 : Int) * 1099511627776 = (47370197805 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082F02AtanRatio) = q11EdgeS003G000082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082F02AtanH0 : Rat := ((8527723359634751754981014768250439165972465694683138489757530528273628181557476192526411855346849399352613870780327293 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G000082F02AtanH1 : Rat := ((37602556351043636309631615824115254710147170668533003793651044472000970256977381072395066246747 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G000082F02AtanH2 : Rat := ((298536131760724026314767720878012171841660740715905084333787107122315533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G000082F02AtanH3 : Rat := ((564375380597302563598707576649629620487946785295 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G000082F02AtanH4 : Rat := ((829874287187563133997887 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G000082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082F02AtanP1 : Rat := ((140245977499380401401 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G000082F02AtanP2 : Rat := ((19668934204756713827651612857423882762801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G000082F02AtanP3 : Rat := ((2758488903917103636369676535617523703127876658468528251084201 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G000082F02AtanP4 : Rat := ((386866972751048622591245754071260720847037078180045073264237302461513808829365601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G000082F02AtanP5 : Rat := ((54256536755696975991021922820110148833660091319303788027060666878526786459613816209750148743561607001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G000082F02AtanP6 : Rat := ((7609261033033783817494478938243330660889518032572007094684266989463903163676363026767405750706589723024536095531991808401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G000082F02AtanH6_exact : hsum (-q11EdgeS003G000082F02AtanDown ^ 2) 6 0 = q11EdgeS003G000082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11842549451 : Int) * (11842549451 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02AtanDown ^ 2) = (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) := pow_two q11EdgeS003G000082F02AtanDown
  have hBridge8 : (q11EdgeS003G000082F02AtanDown ^ 2) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F02AtanDown ^ 2)) = N3.frac (-140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082F02AtanH5_exact : hsum (-q11EdgeS003G000082F02AtanDown ^ 2) 5 1 = q11EdgeS003G000082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11842549451 : Int) * (11842549451 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02AtanDown ^ 2) = (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) := pow_two q11EdgeS003G000082F02AtanDown
  have hBridge8 : (q11EdgeS003G000082F02AtanDown ^ 2) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F02AtanDown ^ 2)) = N3.frac (-140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-140245977499380401401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH6)) = q11EdgeS003G000082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F02AtanDown ^ 2) 5 0 q11EdgeS003G000082F02AtanH6 q11EdgeS003G000082F02AtanH5 q11EdgeS003G000082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f1b74fef92cce502 : q11EdgeS003G000082F02AtanH4 = N3.frac (829874287187563133997887) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanH4_exact : hsum (-q11EdgeS003G000082F02AtanDown ^ 2) 4 2 = q11EdgeS003G000082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11842549451 : Int) * (11842549451 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02AtanDown ^ 2) = (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) := pow_two q11EdgeS003G000082F02AtanDown
  have hBridge8 : (q11EdgeS003G000082F02AtanDown ^ 2) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F02AtanDown ^ 2)) = N3.frac (-140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F02AtanH4 = N3.frac (829874287187563133997887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f1b74fef92cce502
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-140245977499380401401 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-140245977499380401401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH5) = N3.frac (-140245977499380401401) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-140245977499380401401 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829874287187563133997887 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH5)) = N3.frac (829874287187563133997887) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829874287187563133997887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829874287187563133997887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH5)) = q11EdgeS003G000082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F02AtanDown ^ 2) 4 1 q11EdgeS003G000082F02AtanH5 q11EdgeS003G000082F02AtanH4 q11EdgeS003G000082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bc88f44a4d11cbb4 : q11EdgeS003G000082F02AtanH3 = N3.frac (564375380597302563598707576649629620487946785295) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanH3_exact : hsum (-q11EdgeS003G000082F02AtanDown ^ 2) 3 3 = q11EdgeS003G000082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11842549451 : Int) * (11842549451 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02AtanDown ^ 2) = (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) := pow_two q11EdgeS003G000082F02AtanDown
  have hBridge8 : (q11EdgeS003G000082F02AtanDown ^ 2) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F02AtanDown ^ 2)) = N3.frac (-140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F02AtanH3 = N3.frac (564375380597302563598707576649629620487946785295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bc88f44a4d11cbb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F02AtanH4 = N3.frac (829874287187563133997887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f1b74fef92cce502
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-140245977499380401401 : Int) * (829874287187563133997887 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-116386530608221328624809607481493359945839687 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH4) = N3.frac (-116386530608221328624809607481493359945839687) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-116386530608221328624809607481493359945839687 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564375380597302563598707576649629620487946785295 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH4)) = N3.frac (564375380597302563598707576649629620487946785295) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564375380597302563598707576649629620487946785295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564375380597302563598707576649629620487946785295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH4)) = q11EdgeS003G000082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F02AtanDown ^ 2) 3 2 q11EdgeS003G000082F02AtanH4 q11EdgeS003G000082F02AtanH3 q11EdgeS003G000082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b27b06a7135975d6 : q11EdgeS003G000082F02AtanH2 = N3.frac (298536131760724026314767720878012171841660740715905084333787107122315533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanH2_exact : hsum (-q11EdgeS003G000082F02AtanDown ^ 2) 2 4 = q11EdgeS003G000082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11842549451 : Int) * (11842549451 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02AtanDown ^ 2) = (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) := pow_two q11EdgeS003G000082F02AtanDown
  have hBridge8 : (q11EdgeS003G000082F02AtanDown ^ 2) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F02AtanDown ^ 2)) = N3.frac (-140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F02AtanH2 = N3.frac (298536131760724026314767720878012171841660740715905084333787107122315533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b27b06a7135975d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F02AtanH3 = N3.frac (564375380597302563598707576649629620487946785295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bc88f44a4d11cbb4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-140245977499380401401 : Int) * (564375380597302563598707576649629620487946785295 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-79151376928453545700028481372298613525583328244956667337944664198295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH3) = N3.frac (-79151376928453545700028481372298613525583328244956667337944664198295) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-79151376928453545700028481372298613525583328244956667337944664198295 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298536131760724026314767720878012171841660740715905084333787107122315533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH3)) = N3.frac (298536131760724026314767720878012171841660740715905084333787107122315533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298536131760724026314767720878012171841660740715905084333787107122315533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298536131760724026314767720878012171841660740715905084333787107122315533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH3)) = q11EdgeS003G000082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F02AtanDown ^ 2) 2 3 q11EdgeS003G000082F02AtanH3 q11EdgeS003G000082F02AtanH2 q11EdgeS003G000082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_711137579ac7c008 : q11EdgeS003G000082F02AtanH1 = N3.frac (37602556351043636309631615824115254710147170668533003793651044472000970256977381072395066246747) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanH1_exact : hsum (-q11EdgeS003G000082F02AtanDown ^ 2) 1 5 = q11EdgeS003G000082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11842549451 : Int) * (11842549451 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02AtanDown ^ 2) = (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) := pow_two q11EdgeS003G000082F02AtanDown
  have hBridge8 : (q11EdgeS003G000082F02AtanDown ^ 2) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F02AtanDown ^ 2)) = N3.frac (-140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F02AtanH1 = N3.frac (37602556351043636309631615824115254710147170668533003793651044472000970256977381072395066246747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_711137579ac7c008
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F02AtanH2 = N3.frac (298536131760724026314767720878012171841660740715905084333787107122315533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b27b06a7135975d6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-140245977499380401401 : Int) * (298536131760724026314767720878012171841660740715905084333787107122315533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-41868491617666564609260497690053706083965246413498118104831032067996162649081257874117261733 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH2) = N3.frac (-41868491617666564609260497690053706083965246413498118104831032067996162649081257874117261733) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-41868491617666564609260497690053706083965246413498118104831032067996162649081257874117261733 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37602556351043636309631615824115254710147170668533003793651044472000970256977381072395066246747 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH2)) = N3.frac (37602556351043636309631615824115254710147170668533003793651044472000970256977381072395066246747) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37602556351043636309631615824115254710147170668533003793651044472000970256977381072395066246747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37602556351043636309631615824115254710147170668533003793651044472000970256977381072395066246747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH2)) = q11EdgeS003G000082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F02AtanDown ^ 2) 1 4 q11EdgeS003G000082F02AtanH2 q11EdgeS003G000082F02AtanH1 q11EdgeS003G000082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c70be077b6e9d268 : q11EdgeS003G000082F02AtanH0 = N3.frac (8527723359634751754981014768250439165972465694683138489757530528273628181557476192526411855346849399352613870780327293) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanH0_exact : hsum (-q11EdgeS003G000082F02AtanDown ^ 2) 0 6 = q11EdgeS003G000082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11842549451 : Int) * (11842549451 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F02AtanDown ^ 2) = (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) := pow_two q11EdgeS003G000082F02AtanDown
  have hBridge8 : (q11EdgeS003G000082F02AtanDown ^ 2) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F02AtanDown ^ 2)) = N3.frac (-140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F02AtanH0 = N3.frac (8527723359634751754981014768250439165972465694683138489757530528273628181557476192526411855346849399352613870780327293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c70be077b6e9d268
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F02AtanH1 = N3.frac (37602556351043636309631615824115254710147170668533003793651044472000970256977381072395066246747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_711137579ac7c008
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-140245977499380401401 : Int) * (37602556351043636309631615824115254710147170668533003793651044472000970256977381072395066246747 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5273607271927649428164853436912198690115341077034804270021762083335939582388480507990180476665144109571503370492547 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH1) = N3.frac (-5273607271927649428164853436912198690115341077034804270021762083335939582388480507990180476665144109571503370492547) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5273607271927649428164853436912198690115341077034804270021762083335939582388480507990180476665144109571503370492547 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527723359634751754981014768250439165972465694683138489757530528273628181557476192526411855346849399352613870780327293 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH1)) = N3.frac (8527723359634751754981014768250439165972465694683138489757530528273628181557476192526411855346849399352613870780327293) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527723359634751754981014768250439165972465694683138489757530528273628181557476192526411855346849399352613870780327293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527723359634751754981014768250439165972465694683138489757530528273628181557476192526411855346849399352613870780327293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082F02AtanDown ^ 2)) * q11EdgeS003G000082F02AtanH1)) = q11EdgeS003G000082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F02AtanDown ^ 2) 0 5 q11EdgeS003G000082F02AtanH1 q11EdgeS003G000082F02AtanH0 q11EdgeS003G000082F02AtanH1_exact hBridge33
theorem q11EdgeS003G000082F02AtanP0_exact : (q11EdgeS003G000082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G000082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_397a0ee6eef9ffa1 : q11EdgeS003G000082F02AtanP1 = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanP1_exact : (q11EdgeS003G000082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G000082F02AtanP1 = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_397a0ee6eef9ffa1
  have hBridge2 : q11EdgeS003G000082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11842549451 : Int) * (11842549451 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F02AtanDown ^ 2) = (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) := pow_two q11EdgeS003G000082F02AtanDown
  have hBridge10 : (q11EdgeS003G000082F02AtanDown ^ 2) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (140245977499380401401 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F02AtanP0 * (q11EdgeS003G000082F02AtanDown ^ 2)) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140245977499380401401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (140245977499380401401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F02AtanP0 * (q11EdgeS003G000082F02AtanDown ^ 2)) = q11EdgeS003G000082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F02AtanDown ^ 2) 0 q11EdgeS003G000082F02AtanP0 q11EdgeS003G000082F02AtanP1 q11EdgeS003G000082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ef1c6073f8814264 : q11EdgeS003G000082F02AtanP2 = N3.frac (19668934204756713827651612857423882762801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanP2_exact : (q11EdgeS003G000082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G000082F02AtanP2 = N3.frac (19668934204756713827651612857423882762801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ef1c6073f8814264
  have hBridge2 : q11EdgeS003G000082F02AtanP1 = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_397a0ee6eef9ffa1
  have hBridge3 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11842549451 : Int) * (11842549451 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F02AtanDown ^ 2) = (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) := pow_two q11EdgeS003G000082F02AtanDown
  have hBridge10 : (q11EdgeS003G000082F02AtanDown ^ 2) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (140245977499380401401 : Int) * (140245977499380401401 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (19668934204756713827651612857423882762801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F02AtanP1 * (q11EdgeS003G000082F02AtanDown ^ 2)) = N3.frac (19668934204756713827651612857423882762801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19668934204756713827651612857423882762801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (19668934204756713827651612857423882762801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F02AtanP1 * (q11EdgeS003G000082F02AtanDown ^ 2)) = q11EdgeS003G000082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F02AtanDown ^ 2) 1 q11EdgeS003G000082F02AtanP1 q11EdgeS003G000082F02AtanP2 q11EdgeS003G000082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f21853a15d9c8372 : q11EdgeS003G000082F02AtanP3 = N3.frac (2758488903917103636369676535617523703127876658468528251084201) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanP3_exact : (q11EdgeS003G000082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G000082F02AtanP3 = N3.frac (2758488903917103636369676535617523703127876658468528251084201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f21853a15d9c8372
  have hBridge2 : q11EdgeS003G000082F02AtanP2 = N3.frac (19668934204756713827651612857423882762801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ef1c6073f8814264
  have hBridge3 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11842549451 : Int) * (11842549451 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F02AtanDown ^ 2) = (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) := pow_two q11EdgeS003G000082F02AtanDown
  have hBridge10 : (q11EdgeS003G000082F02AtanDown ^ 2) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19668934204756713827651612857423882762801 : Int) * (140245977499380401401 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2758488903917103636369676535617523703127876658468528251084201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F02AtanP2 * (q11EdgeS003G000082F02AtanDown ^ 2)) = N3.frac (2758488903917103636369676535617523703127876658468528251084201) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2758488903917103636369676535617523703127876658468528251084201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2758488903917103636369676535617523703127876658468528251084201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F02AtanP2 * (q11EdgeS003G000082F02AtanDown ^ 2)) = q11EdgeS003G000082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F02AtanDown ^ 2) 2 q11EdgeS003G000082F02AtanP2 q11EdgeS003G000082F02AtanP3 q11EdgeS003G000082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9df6c2af6c9d79ea : q11EdgeS003G000082F02AtanP4 = N3.frac (386866972751048622591245754071260720847037078180045073264237302461513808829365601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanP4_exact : (q11EdgeS003G000082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G000082F02AtanP4 = N3.frac (386866972751048622591245754071260720847037078180045073264237302461513808829365601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9df6c2af6c9d79ea
  have hBridge2 : q11EdgeS003G000082F02AtanP3 = N3.frac (2758488903917103636369676535617523703127876658468528251084201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f21853a15d9c8372
  have hBridge3 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11842549451 : Int) * (11842549451 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F02AtanDown ^ 2) = (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) := pow_two q11EdgeS003G000082F02AtanDown
  have hBridge10 : (q11EdgeS003G000082F02AtanDown ^ 2) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2758488903917103636369676535617523703127876658468528251084201 : Int) * (140245977499380401401 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (386866972751048622591245754071260720847037078180045073264237302461513808829365601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F02AtanP3 * (q11EdgeS003G000082F02AtanDown ^ 2)) = N3.frac (386866972751048622591245754071260720847037078180045073264237302461513808829365601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (386866972751048622591245754071260720847037078180045073264237302461513808829365601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (386866972751048622591245754071260720847037078180045073264237302461513808829365601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F02AtanP3 * (q11EdgeS003G000082F02AtanDown ^ 2)) = q11EdgeS003G000082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F02AtanDown ^ 2) 3 q11EdgeS003G000082F02AtanP3 q11EdgeS003G000082F02AtanP4 q11EdgeS003G000082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5612c702bc4363a1 : q11EdgeS003G000082F02AtanP5 = N3.frac (54256536755696975991021922820110148833660091319303788027060666878526786459613816209750148743561607001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanP5_exact : (q11EdgeS003G000082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G000082F02AtanP5 = N3.frac (54256536755696975991021922820110148833660091319303788027060666878526786459613816209750148743561607001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5612c702bc4363a1
  have hBridge2 : q11EdgeS003G000082F02AtanP4 = N3.frac (386866972751048622591245754071260720847037078180045073264237302461513808829365601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9df6c2af6c9d79ea
  have hBridge3 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11842549451 : Int) * (11842549451 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F02AtanDown ^ 2) = (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) := pow_two q11EdgeS003G000082F02AtanDown
  have hBridge10 : (q11EdgeS003G000082F02AtanDown ^ 2) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (386866972751048622591245754071260720847037078180045073264237302461513808829365601 : Int) * (140245977499380401401 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (54256536755696975991021922820110148833660091319303788027060666878526786459613816209750148743561607001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F02AtanP4 * (q11EdgeS003G000082F02AtanDown ^ 2)) = N3.frac (54256536755696975991021922820110148833660091319303788027060666878526786459613816209750148743561607001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54256536755696975991021922820110148833660091319303788027060666878526786459613816209750148743561607001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (54256536755696975991021922820110148833660091319303788027060666878526786459613816209750148743561607001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F02AtanP4 * (q11EdgeS003G000082F02AtanDown ^ 2)) = q11EdgeS003G000082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F02AtanDown ^ 2) 4 q11EdgeS003G000082F02AtanP4 q11EdgeS003G000082F02AtanP5 q11EdgeS003G000082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_152719ddd7ced738 : q11EdgeS003G000082F02AtanP6 = N3.frac (7609261033033783817494478938243330660889518032572007094684266989463903163676363026767405750706589723024536095531991808401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanP6_exact : (q11EdgeS003G000082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G000082F02AtanP6 = N3.frac (7609261033033783817494478938243330660889518032572007094684266989463903163676363026767405750706589723024536095531991808401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_152719ddd7ced738
  have hBridge2 : q11EdgeS003G000082F02AtanP5 = N3.frac (54256536755696975991021922820110148833660091319303788027060666878526786459613816209750148743561607001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5612c702bc4363a1
  have hBridge3 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11842549451 : Int) * (11842549451 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (140245977499380401401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F02AtanDown ^ 2) = (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanDown) := pow_two q11EdgeS003G000082F02AtanDown
  have hBridge10 : (q11EdgeS003G000082F02AtanDown ^ 2) = N3.frac (140245977499380401401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54256536755696975991021922820110148833660091319303788027060666878526786459613816209750148743561607001 : Int) * (140245977499380401401 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (7609261033033783817494478938243330660889518032572007094684266989463903163676363026767405750706589723024536095531991808401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F02AtanP5 * (q11EdgeS003G000082F02AtanDown ^ 2)) = N3.frac (7609261033033783817494478938243330660889518032572007094684266989463903163676363026767405750706589723024536095531991808401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7609261033033783817494478938243330660889518032572007094684266989463903163676363026767405750706589723024536095531991808401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (7609261033033783817494478938243330660889518032572007094684266989463903163676363026767405750706589723024536095531991808401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F02AtanP5 * (q11EdgeS003G000082F02AtanDown ^ 2)) = q11EdgeS003G000082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F02AtanDown ^ 2) 5 q11EdgeS003G000082F02AtanP5 q11EdgeS003G000082F02AtanP6 q11EdgeS003G000082F02AtanP5_exact hBridge19
def q11EdgeS003G000082F02AtanSeries : QI := ⟨((99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109 : Rat) / (45045 * 2 ^ 494)), ((99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G000082F02AtanShifted : QI := ⟨((99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109 : Rat) / (45045 * 2 ^ 494)), ((99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G000082F02AtanPositive : QI := ⟨((67134225644795698086524407900945176858202824755505839368220476426449454899228658768937731049565880351238208525293431819051849131611450171084138802384448357056036352313 : Rat) / (859165191650390625 * 2 ^ 494)), ((67134225644835664468694136714925435877715039436694679644400797126648368775453977929593297236033597030338626707995813913128492576965784705632397332042925805772925947591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G000082F02AtanValue : QI := ⟨((839883952175 : Rat) / 549755813888), ((52492747011 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_591ac4262ce324a4 : q11EdgeS003G000082F02AtanSeries.lo = N3.frac (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef34122d3055eb2b : q11EdgeS003G000082F02AtanSeries.hi = N3.frac (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanSeries_exact : atser q11EdgeS003G000082F02AtanRatio = q11EdgeS003G000082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082F02AtanRatio q11EdgeS003G000082F02AtanDown q11EdgeS003G000082F02AtanUp q11EdgeS003G000082F02AtanH0 q11EdgeS003G000082F02AtanP6 q11EdgeS003G000082F02AtanSeries
    q11EdgeS003G000082F02AtanDown_exact q11EdgeS003G000082F02AtanUp_exact q11EdgeS003G000082F02AtanH0_exact q11EdgeS003G000082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F02AtanDown = N3.frac (11842549451) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G000082F02AtanUp = N3.frac (47370197805) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G000082F02AtanH0 = N3.frac (8527723359634751754981014768250439165972465694683138489757530528273628181557476192526411855346849399352613870780327293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c70be077b6e9d268
  have hBridge7 : q11EdgeS003G000082F02AtanP6 = N3.frac (7609261033033783817494478938243330660889518032572007094684266989463903163676363026767405750706589723024536095531991808401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_152719ddd7ced738
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11842549451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11842549451 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G000082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11842549451 : Int) * (8527723359634751754981014768250439165972465694683138489757530528273628181557476192526411855346849399352613870780327293 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (100989985590922404956471702959167130575496121493686135340835012280722595399281618008749229020537722768882977150824549925317466143 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanH0) = N3.frac (100989985590922404956471702959167130575496121493686135340835012280722595399281618008749229020537722768882977150824549925317466143) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11842549451 : Int) * (7609261033033783817494478938243330660889518032572007094684266989463903163676363026767405750706589723024536095531991808401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (90113050069269929412321925745624618422528628948290222737121271054413169195312676104321039277724566986486461997672073143515759737851 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanP6) = N3.frac (90113050069269929412321925745624618422528628948290222737121271054413169195312676104321039277724566986486461997672073143515759737851) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (90113050069269929412321925745624618422528628948290222737121271054413169195312676104321039277724566986486461997672073143515759737851 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (90113050069269929412321925745624618422528628948290222737121271054413169195312676104321039277724566986486461997672073143515759737851 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanP6) / (13 : Rat)) = N3.frac (90113050069269929412321925745624618422528628948290222737121271054413169195312676104321039277724566986486461997672073143515759737851) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((100989985590922404956471702959167130575496121493686135340835012280722595399281618008749229020537722768882977150824549925317466143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (90113050069269929412321925745624618422528628948290222737121271054413169195312676104321039277724566986486461997672073143515759737851 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanH0) - ((q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanP6) / (13 : Rat))) = N3.frac (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((100989985590922404956471702959167130575496121493686135340835012280722595399281618008749229020537722768882977150824549925317466143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (90113050069269929412321925745624618422528628948290222737121271054413169195312676104321039277724566986486461997672073143515759737851 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99197638396492560648008151954267185812595448123401547995510018585938946855266246964295813071429161254513772223376456788604454525111712945280767309715539 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanH0) + ((q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanP6) / (13 : Rat))) = N3.frac (99197638396492560648008151954267185812595448123401547995510018585938946855266246964295813071429161254513772223376456788604454525111712945280767309715539) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47370197805 : Int) * 274877906944 - (11842549451 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G000082F02AtanUp - q11EdgeS003G000082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((99197638396492560648008151954267185812595448123401547995510018585938946855266246964295813071429161254513772223376456788604454525111712945280767309715539 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanH0) + ((q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G000082F02AtanUp - q11EdgeS003G000082F02AtanDown)) = N3.frac (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G000082F02AtanSeries.lo = N3.frac (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_591ac4262ce324a4
  have hBridge52 : q11EdgeS003G000082F02AtanSeries.hi = N3.frac (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef34122d3055eb2b
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanH0) - ((q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanP6) / (13 : Rat))) = q11EdgeS003G000082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanH0) + ((q11EdgeS003G000082F02AtanDown * q11EdgeS003G000082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G000082F02AtanUp - q11EdgeS003G000082F02AtanDown)) = q11EdgeS003G000082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_24df6b284b54fc7e : q11EdgeS003G000082F02AtanShifted.lo = N3.frac (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6583785986e61f9 : q11EdgeS003G000082F02AtanShifted.hi = N3.frac (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanShifted_exact : atanS q11EdgeS003G000082F02AtanReduced = q11EdgeS003G000082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082F02AtanReduced q11EdgeS003G000082F02AtanRatio q11EdgeS003G000082F02AtanIndex q11EdgeS003G000082F02AtanSeries q11EdgeS003G000082F02AtanShifted
    q11EdgeS003G000082F02AtanIndex_exact q11EdgeS003G000082F02AtanRatio_exact q11EdgeS003G000082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F02AtanSeries.lo = N3.frac (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_591ac4262ce324a4
  have hBridge5 : q11EdgeS003G000082F02AtanSeries.hi = N3.frac (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef34122d3055eb2b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G000082F02AtanSeries.lo) = N3.frac (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G000082F02AtanSeries.hi) = N3.frac (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G000082F02AtanShifted.lo = N3.frac (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_24df6b284b54fc7e
  have hBridge17 : q11EdgeS003G000082F02AtanShifted.hi = N3.frac (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6583785986e61f9
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G000082F02AtanSeries.lo) = q11EdgeS003G000082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G000082F02AtanSeries.hi) = q11EdgeS003G000082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G000082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9d5a68bfe39f4458 : q11EdgeS003G000082F02AtanPositive.lo = N3.frac (67134225644795698086524407900945176858202824755505839368220476426449454899228658768937731049565880351238208525293431819051849131611450171084138802384448357056036352313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed8cc419eef712cc : q11EdgeS003G000082F02AtanPositive.hi = N3.frac (67134225644835664468694136714925435877715039436694679644400797126648368775453977929593297236033597030338626707995813913128492576965784705632397332042925805772925947591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G000082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F02AtanPositive_exact : atanP q11EdgeS003G000082F02AtanMagnitude = q11EdgeS003G000082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082F02AtanMagnitude q11EdgeS003G000082F02AtanReduced q11EdgeS003G000082F02AtanShifted q11EdgeS003G000082F02AtanPositive
    q11EdgeS003G000082F02AtanReduced_exact q11EdgeS003G000082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F02AtanMagnitude = N3.frac (24632932939806590024549) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (1 : Int) * 1061259268550000000000 < (24632932939806590024549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23571673671256590024548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082F02AtanShifted.lo = N3.frac (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_24df6b284b54fc7e
  have hBridge24 : q11EdgeS003G000082F02AtanShifted.hi = N3.frac (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6583785986e61f9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (99197638398587949469505471146894020431879618635398973601408274075563249320680128355212165676627770910795466931260267846892727164152741177623867929204819 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67134225644795698086524407900945176858202824755505839368220476426449454899228658768937731049565880351238208525293431819051849131611450171084138802384448357056036352313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082F02AtanShifted.hi) = N3.frac (67134225644795698086524407900945176858202824755505839368220476426449454899228658768937731049565880351238208525293431819051849131611450171084138802384448357056036352313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (99197638396492560023524714974226574985204502706222942327386619974287703287015838557212550547912315851568970028745207572253272881244246060716552326408109 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67134225644835664468694136714925435877715039436694679644400797126648368775453977929593297236033597030338626707995813913128492576965784705632397332042925805772925947591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082F02AtanShifted.lo) = N3.frac (67134225644835664468694136714925435877715039436694679644400797126648368775453977929593297236033597030338626707995813913128492576965784705632397332042925805772925947591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082F02AtanPositive.lo = N3.frac (67134225644795698086524407900945176858202824755505839368220476426449454899228658768937731049565880351238208525293431819051849131611450171084138802384448357056036352313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9d5a68bfe39f4458
  have hBridge46 : q11EdgeS003G000082F02AtanPositive.hi = N3.frac (67134225644835664468694136714925435877715039436694679644400797126648368775453977929593297236033597030338626707995813913128492576965784705632397332042925805772925947591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed8cc419eef712cc
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67134225644795698086524407900945176858202824755505839368220476426449454899228658768937731049565880351238208525293431819051849131611450171084138802384448357056036352313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67134225644795698086524407900945176858202824755505839368220476426449454899228658768937731049565880351238208525293431819051849131611450171084138802384448357056036352313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082F02AtanShifted.hi) = q11EdgeS003G000082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67134225644835664468694136714925435877715039436694679644400797126648368775453977929593297236033597030338626707995813913128492576965784705632397332042925805772925947591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67134225644835664468694136714925435877715039436694679644400797126648368775453977929593297236033597030338626707995813913128492576965784705632397332042925805772925947591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082F02AtanShifted.lo) = q11EdgeS003G000082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082F02AtanValue_exact : atanI q11EdgeS003G000082F02AtanArgument = q11EdgeS003G000082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082F02AtanArgument q11EdgeS003G000082F02AtanMagnitude q11EdgeS003G000082F02AtanPositive q11EdgeS003G000082F02AtanValue
    q11EdgeS003G000082F02AtanMagnitude_exact q11EdgeS003G000082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F02AtanArgument = N3.frac (24632932939806590024549) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (0 : Int) * 1061259268550000000000 ≤ (24632932939806590024549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24632932939806590024549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082F02AtanPositive.lo = N3.frac (67134225644795698086524407900945176858202824755505839368220476426449454899228658768937731049565880351238208525293431819051849131611450171084138802384448357056036352313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9d5a68bfe39f4458
  have hBridge10 : q11EdgeS003G000082F02AtanPositive.hi = N3.frac (67134225644835664468694136714925435877715039436694679644400797126648368775453977929593297236033597030338626707995813913128492576965784705632397332042925805772925947591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed8cc419eef712cc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1679767904350 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67134225644795698086524407900945176858202824755505839368220476426449454899228658768937731049565880351238208525293431819051849131611450171084138802384448357056036352313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18803201083103865954857971034087561399588417782887078863186828494734897127118461426802256102515014812971283855464993689968437080442033711837683854491384978296052645888 rfl
  have hInt13 : (67134225644795698086524407900945176858202824755505839368220476426449454899228658768937731049565880351238208525293431819051849131611450171084138802384448357056036352313 : Int) * 1099511627776 < ((1679767904350 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25140287494703593439699543720922806176175833259720304102579023144741624740111645560172490276389671387308217429648681725133267314705947791794141451108615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G000082F02AtanPositive.lo) = N3.frac (1679767904350) 1099511627776 := root129_rdn_cert (1679767904350 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1679767904352 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67134225644835664468694136714925435877715039436694679644400797126648368775453977929593297236033597030338626707995813913128492576965784705632397332042925805772925947591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18803214421052637532224956353058103452530825648973508670836859890992832137411987397851419235296164038095685381277120578772001863701096979074771545386226466087675887615 rfl
  have hInt17 : (67134225644835664468694136714925435877715039436694679644400797126648368775453977929593297236033597030338626707995813913128492576965784705632397332042925805772925947591 : Int) * 1099511627776 ≤ (1679767904352 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25140274156754821862332558401952264123233425393633874294928991748483689729818119589123327143608522162183815903836554836329702531446884524557053760213773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G000082F02AtanPositive.hi) = N3.frac (1679767904352) 1099511627776 := root129_rup_cert (1679767904352 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082F02AtanValue.lo = N3.frac (839883952175) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G000082F02AtanValue.hi = N3.frac (52492747011) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679767904350 : Int) * 549755813888 = (839883952175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082F02AtanPositive.lo) = q11EdgeS003G000082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679767904352 : Int) * 34359738368 = (52492747011 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082F02AtanPositive.hi) = q11EdgeS003G000082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082F02 : EV := ⟨⟨((3506203157299 : Rat) / 1099511627776), ((1753101578721 : Rat) / 549755813888)⟩, ⟨((1744946398661 : Rat) / 1099511627776), ((872473199345 : Rat) / 549755813888)⟩, ⟨((839883952175 : Rat) / 549755813888), ((52492747011 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G000082F02AtU_exact : edge q11EdgeS003G000082F02U q11EdgeS003G000082Y = q11EdgeS003G000082F02 := by
  refine q11Edge082_exact q11EdgeS003G000082F02U q11EdgeS003G000082Y q11EdgeS003G000082F02LogArgument q11EdgeS003G000082F02AtanArgument q11EdgeS003G000082F02LogValue q11EdgeS003G000082F02AtanValue q11EdgeS003G000082F02
    q11EdgeS003G000082F02LogArgument_exact q11EdgeS003G000082F02AtanArgument_exact q11EdgeS003G000082F02LogValue_exact q11EdgeS003G000082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F02U = N3.frac (24632932939806590024549) (5042953842797936005000) := rfl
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
  have hInt18 : (0 : Int) * 5042953842797936005000 ≤ (24632932939806590024549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24632932939806590024549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082F02LogValue.lo = N3.frac (1744946398661) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G000082F02LogValue.hi = N3.frac (872473199345) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1744946398661 : Int) * (1099511627776 : Int) = (1744946398661 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.lo) = N3.frac (1744946398661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (872473199345 : Int) * (549755813888 : Int) = (872473199345 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.hi) = N3.frac (872473199345) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082F02AtanValue.lo = N3.frac (839883952175) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G000082F02AtanValue.hi = N3.frac (52492747011) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1744946398661 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645434770885 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.lo) - (1 : Rat)) = N3.frac (645434770885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27047738480458502590783553536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24632932939806590024549 : Int) * (645434770885 : Int) * (27047738480458502590783553536000 : Int) = (77555860625510419164428830929053 : Int) * 5042953842797936005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.lo) - (1 : Rat))) = N3.frac (77555860625510419164428830929053) (27047738480458502590783553536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (839883952175 : Int) * (4331864366010932055555178496 : Int) = (1392710357425193252494140625 : Int) * 1008590768559587201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082F02AtanValue.lo) = N3.frac (1392710357425193252494140625) (4331864366010932055555178496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27047738480458502590783553536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1108957277698798606222125694976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((77555860625510419164428830929053 : Int) * 4331864366010932055555178496 + (1392710357425193252494140625 : Int) * 27047738480458502590783553536000) * (1108957277698798606222125694976000 : Int) = (3536324137146776658380082068091173 : Int) * 27047738480458502590783553536000 * 4331864366010932055555178496 := rfl
  have hBridge57 : ((q11EdgeS003G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F02AtanValue.lo)) = N3.frac (3536324137146776658380082068091173) (1108957277698798606222125694976000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((872473199345 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (322717385457 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.hi) - (1 : Rat)) = N3.frac (322717385457) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2772393194246996515555314237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24632932939806590024549 : Int) * (322717385457 : Int) * (2772393194246996515555314237440000 : Int) = (7949475714471995491981150725583893 : Int) * 5042953842797936005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.hi) - (1 : Rat))) = N3.frac (7949475714471995491981150725583893) (2772393194246996515555314237440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270741522875683253472198656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (52492747011 : Int) * (270741522875683253472198656 : Int) = (87044397339178216881328125 : Int) * 1008590768559587201 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082F02AtanValue.hi) = N3.frac (87044397339178216881328125) (270741522875683253472198656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2772393194246996515555314237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270741522875683253472198656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2772393194246996515555314237440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7949475714471995491981150725583893 : Int) * 270741522875683253472198656 + (87044397339178216881328125 : Int) * 2772393194246996515555314237440000) * (2772393194246996515555314237440000 : Int) = (8840810343225180432845950725583893 : Int) * 2772393194246996515555314237440000 * 270741522875683253472198656 := rfl
  have hBridge77 : ((q11EdgeS003G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F02AtanValue.hi)) = N3.frac (8840810343225180432845950725583893) (2772393194246996515555314237440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1108957277698798606222125694976000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3506203157299 : Int) * 1108957277698798606222125694976000 ≤ (3536324137146776658380082068091173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579477611848167747308272377397248 rfl
  have hInt80 : (3536324137146776658380082068091173 : Int) * 1099511627776 < ((3506203157299 : Int)+1) * 1108957277698798606222125694976000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529479665850630858913853317578751 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F02AtanValue.lo))) = N3.frac (3506203157299) 1099511627776 := root129_rdn_cert (3506203157299 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2772393194246996515555314237440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3506203157442 : Int)-1) * 2772393194246996515555314237440000 < (8840810343225180432845950725583893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1656572158787687737965303685971967 rfl
  have hInt84 : (8840810343225180432845950725583893 : Int) * 1099511627776 ≤ (3506203157442 : Int) * 2772393194246996515555314237440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1115821035459308777590010551468032 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F02AtanValue.hi))) = N3.frac (3506203157442) 1099511627776 := root129_rup_cert (3506203157442 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082F02.g.lo = N3.frac (3506203157299) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3506203157299 : Int) * 1099511627776 = (3506203157299 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F02AtanValue.lo))) = q11EdgeS003G000082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082F02.g.hi = N3.frac (1753101578721) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3506203157442 : Int) * 549755813888 = (1753101578721 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F02AtanValue.hi))) = q11EdgeS003G000082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082F02.l.lo = N3.frac (1744946398661) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1744946398661 : Int) * 1099511627776 = (1744946398661 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.lo) = q11EdgeS003G000082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082F02.l.hi = N3.frac (872473199345) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (872473199345 : Int) * 549755813888 = (872473199345 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F02LogValue.hi) = q11EdgeS003G000082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082F02.a.lo = N3.frac (839883952175) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (839883952175 : Int) * 549755813888 = (839883952175 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G000082F02AtanValue.lo = q11EdgeS003G000082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082F02.a.hi = N3.frac (52492747011) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (52492747011 : Int) * 34359738368 = (52492747011 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G000082F02AtanValue.hi = q11EdgeS003G000082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082F02_exact : edge (q11EdgeS003G000082X + frequencyEdge 2) q11EdgeS003G000082Y = q11EdgeS003G000082F02 := by
  rw [q11EdgeS003G000082F02U_exact]
  exact q11EdgeS003G000082F02AtU_exact

end Li2Lean.P0.Q11Data
end
