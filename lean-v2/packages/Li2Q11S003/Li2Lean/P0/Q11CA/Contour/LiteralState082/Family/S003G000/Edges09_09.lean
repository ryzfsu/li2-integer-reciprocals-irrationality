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
def q11EdgeS003G000082F00U : Rat := ((14547025254210718014549 : Rat) / 5042953842797936005000)
def q11EdgeS003G000082F00LogArgument : Rat := ((212742214981727686093380986922547472575673401 : Rat) / 25431383460590469848806464288075360025000000)
def q11EdgeS003G000082F00AtanArgument : Rat := ((14547025254210718014549 : Rat) / 1061259268550000000000)
theorem q11EdgeS003G000082F00U_exact : q11EdgeS003G000082X + frequencyEdge 0 = q11EdgeS003G000082F00U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 2 + (1 : Int) * 5042953842797936005000) * (5042953842797936005000 : Int) = (14547025254210718014549 : Int) * 5042953842797936005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G000082X + frequencyEdge 0) = N3.frac (14547025254210718014549) (5042953842797936005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082F00U = N3.frac (14547025254210718014549) (5042953842797936005000) := rfl
  have hInt9 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14547025254210718014549 : Int) * 5042953842797936005000 = (14547025254210718014549 : Int) * 5042953842797936005000 := rfl
  have hBridge12 : (q11EdgeS003G000082X + frequencyEdge 0) = q11EdgeS003G000082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082F00LogArgument_exact : q11EdgeS003G000082F00U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082F00LogArgument := by
  have hBridge1 : q11EdgeS003G000082F00U = N3.frac (14547025254210718014549) (5042953842797936005000) := rfl
  have hInt2 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14547025254210718014549 : Int) * (14547025254210718014549 : Int) * (25431383460590469848806464288075360025000000 : Int) = (211615943746644405074278486922547472575673401 : Int) * 5042953842797936005000 * 5042953842797936005000 := rfl
  have hBridge6 : (q11EdgeS003G000082F00U * q11EdgeS003G000082F00U) = N3.frac (211615943746644405074278486922547472575673401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00U ^ 2) = (q11EdgeS003G000082F00U * q11EdgeS003G000082F00U) := pow_two q11EdgeS003G000082F00U
  have hBridge8 : (q11EdgeS003G000082F00U ^ 2) = N3.frac (211615943746644405074278486922547472575673401) (25431383460590469848806464288075360025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211615943746644405074278486922547472575673401 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 25431383460590469848806464288075360025000000) * (25431383460590469848806464288075360025000000 : Int) = (212742214981727686093380986922547472575673401 : Int) * 25431383460590469848806464288075360025000000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082F00U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (212742214981727686093380986922547472575673401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082F00LogArgument = N3.frac (212742214981727686093380986922547472575673401) (25431383460590469848806464288075360025000000) := rfl
  have hInt23 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212742214981727686093380986922547472575673401 : Int) * 25431383460590469848806464288075360025000000 = (212742214981727686093380986922547472575673401 : Int) * 25431383460590469848806464288075360025000000 := rfl
  have hBridge26 : ((q11EdgeS003G000082F00U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082F00AtanArgument_exact : q11EdgeS003G000082F00U / q11EdgeS003G000082Y = q11EdgeS003G000082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G000082F00U = N3.frac (14547025254210718014549) (5042953842797936005000) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14547025254210718014549 : Int) * 1008590768559587201 * (1061259268550000000000 : Int) = (14547025254210718014549 : Int) * 5042953842797936005000 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082F00U / q11EdgeS003G000082Y) = N3.frac (14547025254210718014549) (1061259268550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082F00AtanArgument = N3.frac (14547025254210718014549) (1061259268550000000000) := rfl
  have hInt10 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14547025254210718014549 : Int) * 1061259268550000000000 = (14547025254210718014549 : Int) * 1061259268550000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082F00U / q11EdgeS003G000082Y) = q11EdgeS003G000082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082F00LogK : Int := 3
def q11EdgeS003G000082F00LogDown : Rat := ((1149723821817 : Rat) / 1099511627776)
def q11EdgeS003G000082F00LogUp : Rat := ((574861910909 : Rat) / 549755813888)
def q11EdgeS003G000082F00LogY : Rat := ((50212194041 : Rat) / 2249235449593)
theorem q11EdgeS003G000082F00LogK_exact : logRed q11EdgeS003G000082F00LogArgument = q11EdgeS003G000082F00LogK := by
  have hBridge1 : q11EdgeS003G000082F00LogArgument = N3.frac (212742214981727686093380986922547472575673401) (25431383460590469848806464288075360025000000) := rfl
  have hInt2 : (25431383460590469848806464288075360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4915976736943722833642030782745649262886601 : Int) * 212742214981727686093380986922547472575673401 + (-41123825663543798287649809939021277352056987 : Int) * 25431383460590469848806464288075360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082F00LogArgument.num = (212742214981727686093380986922547472575673401 : Int) ∧ q11EdgeS003G000082F00LogArgument.den = (25431383460590469848806464288075360025000000 : Nat) := N3.canonical hInt2 (4915976736943722833642030782745649262886601) (-41123825663543798287649809939021277352056987) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212742214981727686093380986922547472575673401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212742214981727686093380986922547472575673401 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212742214981727686093380986922547472575673401 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25431383460590469848806464288075360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25431383460590469848806464288075360025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25431383460590469848806464288075360025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (203451067684723758790451714304602880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212742214981727686093380986922547472575673401 : Int) * 1 * (203451067684723758790451714304602880200000000 : Int) = (212742214981727686093380986922547472575673401 : Int) * 25431383460590469848806464288075360025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082F00LogArgument / pow2z (3 : Int)) = N3.frac (212742214981727686093380986922547472575673401) (203451067684723758790451714304602880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (203451067684723758790451714304602880200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203451067684723758790451714304602880199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212742214981727686093380986922547472575673401 : Int) * 3 ≤ (4 : Int) * 203451067684723758790451714304602880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175577625793711976881663896450769103072979797 rfl
  have hBridge42 : (q11EdgeS003G000082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (203451067684723758790451714304602880200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203451067684723758790451714304602880199999999 rfl
  have hInt45 : (2 : Int) * 203451067684723758790451714304602880200000000 ≤ (212742214981727686093380986922547472575673401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231324509575735540699239532158436657327020203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G000082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G000082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212742214981727686093380986922547472575673401 : Int) - (Nat.log2 25431383460590469848806464288075360025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G000082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G000082F00LogDown_exact : rdn (q11EdgeS003G000082F00LogArgument / pow2z q11EdgeS003G000082F00LogK) = q11EdgeS003G000082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G000082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G000082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F00LogArgument = N3.frac (212742214981727686093380986922547472575673401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203451067684723758790451714304602880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212742214981727686093380986922547472575673401 : Int) * 1 * (203451067684723758790451714304602880200000000 : Int) = (212742214981727686093380986922547472575673401 : Int) * 25431383460590469848806464288075360025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F00LogArgument / pow2z q11EdgeS003G000082F00LogK) = N3.frac (212742214981727686093380986922547472575673401) (203451067684723758790451714304602880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203451067684723758790451714304602880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1149723821817 : Int) * 203451067684723758790451714304602880200000000 ≤ (212742214981727686093380986922547472575673401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1396648839493052452108510303583149455986176 rfl
  have hInt18 : (212742214981727686093380986922547472575673401 : Int) * 1099511627776 < ((1149723821817 : Int)+1) * 203451067684723758790451714304602880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202054418845230706338343204001019730744013823 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082F00LogArgument / pow2z q11EdgeS003G000082F00LogK)) = N3.frac (1149723821817) 1099511627776 := root129_rdn_cert (1149723821817 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082F00LogDown = N3.frac (1149723821817) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149723821817 : Int) * 1099511627776 = (1149723821817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082F00LogArgument / pow2z q11EdgeS003G000082F00LogK)) = q11EdgeS003G000082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082F00LogUp_exact : rup (q11EdgeS003G000082F00LogArgument / pow2z q11EdgeS003G000082F00LogK) = q11EdgeS003G000082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G000082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G000082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F00LogArgument = N3.frac (212742214981727686093380986922547472575673401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203451067684723758790451714304602880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212742214981727686093380986922547472575673401 : Int) * 1 * (203451067684723758790451714304602880200000000 : Int) = (212742214981727686093380986922547472575673401 : Int) * 25431383460590469848806464288075360025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F00LogArgument / pow2z q11EdgeS003G000082F00LogK) = N3.frac (212742214981727686093380986922547472575673401) (203451067684723758790451714304602880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203451067684723758790451714304602880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1149723821818 : Int)-1) * 203451067684723758790451714304602880200000000 < (212742214981727686093380986922547472575673401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1396648839493052452108510303583149455986175 rfl
  have hInt18 : (212742214981727686093380986922547472575673401 : Int) * 1099511627776 ≤ (1149723821818 : Int) * 203451067684723758790451714304602880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202054418845230706338343204001019730744013824 rfl
  have hBridge19 : (rup (q11EdgeS003G000082F00LogArgument / pow2z q11EdgeS003G000082F00LogK)) = N3.frac (1149723821818) 1099511627776 := root129_rup_cert (1149723821818 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082F00LogUp = N3.frac (574861910909) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149723821818 : Int) * 549755813888 = (574861910909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082F00LogArgument / pow2z q11EdgeS003G000082F00LogK)) = q11EdgeS003G000082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082F00LogY_exact : logCoordinate q11EdgeS003G000082F00LogDown = q11EdgeS003G000082F00LogY := by
  have hBridge1 : q11EdgeS003G000082F00LogDown = N3.frac (1149723821817) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1149723821817 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (50212194041 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082F00LogDown - (1 : Rat)) = N3.frac (50212194041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1149723821817 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2249235449593 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082F00LogDown + (1 : Rat)) = N3.frac (2249235449593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50212194041 : Int) * 1099511627776 * (2249235449593 : Int) = (50212194041 : Int) * 1099511627776 * (2249235449593 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082F00LogDown - (1 : Rat)) / (q11EdgeS003G000082F00LogDown + (1 : Rat))) = N3.frac (50212194041) (2249235449593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082F00LogDown = ((q11EdgeS003G000082F00LogDown - (1 : Rat)) / (q11EdgeS003G000082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082F00LogDown = N3.frac (50212194041) (2249235449593) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt23 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50212194041 : Int) * 2249235449593 = (50212194041 : Int) * 2249235449593 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082F00LogDown = q11EdgeS003G000082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082F00LogH0 : Rat := ((11484830693580651319284323261655817677434877027367477402314754522980506477502356674414620785284658597655223059861282446602514092 : Rat) / 11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785)
def q11EdgeS003G000082F00LogH1 : Rat := ((756817613982181169046507977938703370261630855186502094823071236577470392042306525551875313404311437347 : Rat) / 2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465)
def q11EdgeS003G000082F00LogH2 : Rat := ((89763005094747337641229043515866308101648349215879339315372372714824312622432 : Rat) / 448655253111847423634551895548968093219764934327024984132466620738319552165785)
def q11EdgeS003G000082F00LogH3 : Rat := ((2534797381220616401702001803005153375084716805293455 : Rat) / 17736703797152667144342713789841369675628394598502293)
def q11EdgeS003G000082F00LogH4 : Rat := ((55672352564637772605709268 : Rat) / 500846950662876659542699251)
def q11EdgeS003G000082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082F00LogP1 : Rat := ((2521264430411035909681 : Rat) / 5059060107705824843865649)
def q11EdgeS003G000082F00LogP2 : Rat := ((6356774328055885337231746412707287189521761 : Rat) / 25594089173380472069758605757346853788785562191201)
def q11EdgeS003G000082F00LogP3 : Rat := ((16027109005477317271490235246933863537795332968184024883980068241 : Rat) / 129482035530114696575628252683684875388099548146327556748186614931693954449)
def q11EdgeS003G000082F00LogP4 : Rat := ((40408579857830352538055899536725058391549483897990325245987633383804655463311892541121 : Rat) / 655057400614951496091620023671239548888022793711470597233115122713986126076386402195020516481822401)
def q11EdgeS003G000082F00LogP5 : Rat := ((101880715078971502209341193460051102249593257180419140323976135415688802871241915431075879897695388934492401 : Rat) / 3313974763708574169129167305723978649483696045852655723972705461605457308299292746266368543368256723659335430611681122603249)
def q11EdgeS003G000082F00LogP6 : Rat := ((256868223073452121905514189969067128833750774042741180967417072876368962504066599468826538040440568645838016152724615363016834081 : Rat) / 16765597525021884673061346647425866620138557593126651559726101283571580985432714891657511706630519880615241091497955455941880282988716128815286893601)
theorem q11EdgeS003G000082F00LogH6_exact : hsum (q11EdgeS003G000082F00LogY ^ 2) 6 0 = q11EdgeS003G000082F00LogH6 := by
  have hBridge1 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt2 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge6 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge8 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082F00LogH5_exact : hsum (q11EdgeS003G000082F00LogY ^ 2) 5 1 = q11EdgeS003G000082F00LogH5 := by
  have hBridge1 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt2 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge6 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge8 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2521264430411035909681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5059060107705824843865649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH6)) = q11EdgeS003G000082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F00LogY ^ 2) 5 0 q11EdgeS003G000082F00LogH6 q11EdgeS003G000082F00LogH5 q11EdgeS003G000082F00LogH6_exact hBridge32
theorem q11EdgeS003G000082F00LogH4_exact : hsum (q11EdgeS003G000082F00LogY ^ 2) 4 2 = q11EdgeS003G000082F00LogH4 := by
  have hBridge1 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt2 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge6 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge8 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F00LogH4 = N3.frac (55672352564637772605709268) (500846950662876659542699251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55649661184764073282522139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2521264430411035909681 : Int) * (1 : Int) * (55649661184764073282522139 : Int) = (2521264430411035909681 : Int) * 5059060107705824843865649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH5) = N3.frac (2521264430411035909681) (55649661184764073282522139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55649661184764073282522139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (500846950662876659542699251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55649661184764073282522139 + (2521264430411035909681 : Int) * 9) * (500846950662876659542699251 : Int) = (55672352564637772605709268 : Int) * 9 * 55649661184764073282522139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH5)) = N3.frac (55672352564637772605709268) (500846950662876659542699251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (500846950662876659542699251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (500846950662876659542699251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55672352564637772605709268 : Int) * 500846950662876659542699251 = (55672352564637772605709268 : Int) * 500846950662876659542699251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH5)) = q11EdgeS003G000082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F00LogY ^ 2) 4 1 q11EdgeS003G000082F00LogH5 q11EdgeS003G000082F00LogH4 q11EdgeS003G000082F00LogH5_exact hBridge32
theorem q11EdgeS003G000082F00LogH3_exact : hsum (q11EdgeS003G000082F00LogY ^ 2) 3 3 = q11EdgeS003G000082F00LogH3 := by
  have hBridge1 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt2 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge6 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge8 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F00LogH3 = N3.frac (2534797381220616401702001803005153375084716805293455) (17736703797152667144342713789841369675628394598502293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F00LogH4 = N3.frac (55672352564637772605709268) (500846950662876659542699251) := rfl
  have hInt19 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (500846950662876659542699251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2533814828164666734906101969977338525089770656928899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2521264430411035909681 : Int) * (55672352564637772605709268 : Int) * (2533814828164666734906101969977338525089770656928899 : Int) = (140364722278523827985690432544978570706592623508 : Int) * 5059060107705824843865649 * 500846950662876659542699251 := rfl
  have hBridge23 : ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH4) = N3.frac (140364722278523827985690432544978570706592623508) (2533814828164666734906101969977338525089770656928899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2533814828164666734906101969977338525089770656928899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17736703797152667144342713789841369675628394598502293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2533814828164666734906101969977338525089770656928899 + (140364722278523827985690432544978570706592623508 : Int) * 7) * (17736703797152667144342713789841369675628394598502293 : Int) = (2534797381220616401702001803005153375084716805293455 : Int) * 7 * 2533814828164666734906101969977338525089770656928899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH4)) = N3.frac (2534797381220616401702001803005153375084716805293455) (17736703797152667144342713789841369675628394598502293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17736703797152667144342713789841369675628394598502293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17736703797152667144342713789841369675628394598502293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2534797381220616401702001803005153375084716805293455 : Int) * 17736703797152667144342713789841369675628394598502293 = (2534797381220616401702001803005153375084716805293455 : Int) * 17736703797152667144342713789841369675628394598502293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH4)) = q11EdgeS003G000082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F00LogY ^ 2) 3 2 q11EdgeS003G000082F00LogH4 q11EdgeS003G000082F00LogH3 q11EdgeS003G000082F00LogH4_exact hBridge32
theorem q11EdgeS003G000082F00LogH2_exact : hsum (q11EdgeS003G000082F00LogY ^ 2) 2 4 = q11EdgeS003G000082F00LogH2 := by
  have hBridge1 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt2 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge6 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge8 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F00LogH2 = N3.frac (89763005094747337641229043515866308101648349215879339315372372714824312622432) (448655253111847423634551895548968093219764934327024984132466620738319552165785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F00LogH3 = N3.frac (2534797381220616401702001803005153375084716805293455) (17736703797152667144342713789841369675628394598502293) := rfl
  have hInt19 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17736703797152667144342713789841369675628394598502293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89731050622369484726910379109793618643952986865404996826493324147663910433157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2521264430411035909681 : Int) * (2534797381220616401702001803005153375084716805293455 : Int) * (89731050622369484726910379109793618643952986865404996826493324147663910433157 : Int) = (6390894475570582863732881214537891539072470094868497775809713432080437855 : Int) * 5059060107705824843865649 * 17736703797152667144342713789841369675628394598502293 := rfl
  have hBridge23 : ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH3) = N3.frac (6390894475570582863732881214537891539072470094868497775809713432080437855) (89731050622369484726910379109793618643952986865404996826493324147663910433157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89731050622369484726910379109793618643952986865404996826493324147663910433157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (448655253111847423634551895548968093219764934327024984132466620738319552165785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89731050622369484726910379109793618643952986865404996826493324147663910433157 + (6390894475570582863732881214537891539072470094868497775809713432080437855 : Int) * 5) * (448655253111847423634551895548968093219764934327024984132466620738319552165785 : Int) = (89763005094747337641229043515866308101648349215879339315372372714824312622432 : Int) * 5 * 89731050622369484726910379109793618643952986865404996826493324147663910433157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH3)) = N3.frac (89763005094747337641229043515866308101648349215879339315372372714824312622432) (448655253111847423634551895548968093219764934327024984132466620738319552165785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (448655253111847423634551895548968093219764934327024984132466620738319552165785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (448655253111847423634551895548968093219764934327024984132466620738319552165785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89763005094747337641229043515866308101648349215879339315372372714824312622432 : Int) * 448655253111847423634551895548968093219764934327024984132466620738319552165785 = (89763005094747337641229043515866308101648349215879339315372372714824312622432 : Int) * 448655253111847423634551895548968093219764934327024984132466620738319552165785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH3)) = q11EdgeS003G000082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F00LogY ^ 2) 2 3 q11EdgeS003G000082F00LogH3 q11EdgeS003G000082F00LogH2 q11EdgeS003G000082F00LogH3_exact hBridge32
theorem q11EdgeS003G000082F00LogH1_exact : hsum (q11EdgeS003G000082F00LogY ^ 2) 1 5 = q11EdgeS003G000082F00LogH1 := by
  have hBridge1 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt2 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge6 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge8 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F00LogH1 = N3.frac (756817613982181169046507977938703370261630855186502094823071236577470392042306525551875313404311437347) (2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F00LogH2 = N3.frac (89763005094747337641229043515866308101648349215879339315372372714824312622432) (448655253111847423634551895548968093219764934327024984132466620738319552165785) := rfl
  have hInt19 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (448655253111847423634551895548968093219764934327024984132466620738319552165785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2521264430411035909681 : Int) * (89763005094747337641229043515866308101648349215879339315372372714824312622432 : Int) * (2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465 : Int) = (226316271912191060686850598421691295964528449753555018823269842816416424080231016626616867806564192 : Int) * 5059060107705824843865649 * 448655253111847423634551895548968093219764934327024984132466620738319552165785 := rfl
  have hBridge23 : ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH2) = N3.frac (226316271912191060686850598421691295964528449753555018823269842816416424080231016626616867806564192) (2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465 + (226316271912191060686850598421691295964528449753555018823269842816416424080231016626616867806564192 : Int) * 3) * (2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465 : Int) = (756817613982181169046507977938703370261630855186502094823071236577470392042306525551875313404311437347 : Int) * 3 * 2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH2)) = N3.frac (756817613982181169046507977938703370261630855186502094823071236577470392042306525551875313404311437347) (2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (756817613982181169046507977938703370261630855186502094823071236577470392042306525551875313404311437347 : Int) * 2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465 = (756817613982181169046507977938703370261630855186502094823071236577470392042306525551875313404311437347 : Int) * 2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH2)) = q11EdgeS003G000082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F00LogY ^ 2) 1 4 q11EdgeS003G000082F00LogH2 q11EdgeS003G000082F00LogH1 q11EdgeS003G000082F00LogH2_exact hBridge32
theorem q11EdgeS003G000082F00LogH0_exact : hsum (q11EdgeS003G000082F00LogY ^ 2) 0 6 = q11EdgeS003G000082F00LogH0 := by
  have hBridge1 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt2 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge6 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge8 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F00LogH0 = N3.frac (11484830693580651319284323261655817677434877027367477402314754522980506477502356674414620785284658597655223059861282446602514092) (11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F00LogH1 = N3.frac (756817613982181169046507977938703370261630855186502094823071236577470392042306525551875313404311437347) (2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465) := rfl
  have hInt19 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2521264430411035909681 : Int) * (756817613982181169046507977938703370261630855186502094823071236577470392042306525551875313404311437347 : Int) * (11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785 : Int) = (1908137330441823251758547322231656973870228488025318749330098517596904245307308601653782513649050175625792791807356782256307 : Int) * 5059060107705824843865649 * 2269773893130806933957463382020845036896998980210245619412743900203961926854678883605746089609514619465 := rfl
  have hBridge23 : ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH1) = N3.frac (1908137330441823251758547322231656973870228488025318749330098517596904245307308601653782513649050175625792791807356782256307) (11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785 + (1908137330441823251758547322231656973870228488025318749330098517596904245307308601653782513649050175625792791807356782256307 : Int) * 1) * (11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785 : Int) = (11484830693580651319284323261655817677434877027367477402314754522980506477502356674414620785284658597655223059861282446602514092 : Int) * 1 * 11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH1)) = N3.frac (11484830693580651319284323261655817677434877027367477402314754522980506477502356674414620785284658597655223059861282446602514092) (11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11484830693580651319284323261655817677434877027367477402314754522980506477502356674414620785284658597655223059861282446602514092 : Int) * 11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785 = (11484830693580651319284323261655817677434877027367477402314754522980506477502356674414620785284658597655223059861282446602514092 : Int) * 11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082F00LogY ^ 2) * q11EdgeS003G000082F00LogH1)) = q11EdgeS003G000082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F00LogY ^ 2) 0 5 q11EdgeS003G000082F00LogH1 q11EdgeS003G000082F00LogH0 q11EdgeS003G000082F00LogH1_exact hBridge32
theorem q11EdgeS003G000082F00LogP0_exact : (q11EdgeS003G000082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082F00LogP0 := by
  have hBridge1 : q11EdgeS003G000082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082F00LogP1_exact : (q11EdgeS003G000082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082F00LogP1 := by
  have hBridge1 : q11EdgeS003G000082F00LogP1 = N3.frac (2521264430411035909681) (5059060107705824843865649) := rfl
  have hBridge2 : q11EdgeS003G000082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt4 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge8 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge10 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2521264430411035909681 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 1 * 5059060107705824843865649 := rfl
  have hBridge15 : (q11EdgeS003G000082F00LogP0 * (q11EdgeS003G000082F00LogY ^ 2)) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2521264430411035909681 : Int) * 5059060107705824843865649 = (2521264430411035909681 : Int) * 5059060107705824843865649 := rfl
  have hBridge19 : (q11EdgeS003G000082F00LogP0 * (q11EdgeS003G000082F00LogY ^ 2)) = q11EdgeS003G000082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F00LogY ^ 2) 0 q11EdgeS003G000082F00LogP0 q11EdgeS003G000082F00LogP1 q11EdgeS003G000082F00LogP0_exact hBridge19
theorem q11EdgeS003G000082F00LogP2_exact : (q11EdgeS003G000082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082F00LogP2 := by
  have hBridge1 : q11EdgeS003G000082F00LogP2 = N3.frac (6356774328055885337231746412707287189521761) (25594089173380472069758605757346853788785562191201) := rfl
  have hBridge2 : q11EdgeS003G000082F00LogP1 = N3.frac (2521264430411035909681) (5059060107705824843865649) := rfl
  have hBridge3 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt4 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge8 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge10 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge9.trans hBridge8
  have hInt11 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25594089173380472069758605757346853788785562191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2521264430411035909681 : Int) * (2521264430411035909681 : Int) * (25594089173380472069758605757346853788785562191201 : Int) = (6356774328055885337231746412707287189521761 : Int) * 5059060107705824843865649 * 5059060107705824843865649 := rfl
  have hBridge15 : (q11EdgeS003G000082F00LogP1 * (q11EdgeS003G000082F00LogY ^ 2)) = N3.frac (6356774328055885337231746412707287189521761) (25594089173380472069758605757346853788785562191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25594089173380472069758605757346853788785562191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25594089173380472069758605757346853788785562191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6356774328055885337231746412707287189521761 : Int) * 25594089173380472069758605757346853788785562191201 = (6356774328055885337231746412707287189521761 : Int) * 25594089173380472069758605757346853788785562191201 := rfl
  have hBridge19 : (q11EdgeS003G000082F00LogP1 * (q11EdgeS003G000082F00LogY ^ 2)) = q11EdgeS003G000082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F00LogY ^ 2) 1 q11EdgeS003G000082F00LogP1 q11EdgeS003G000082F00LogP2 q11EdgeS003G000082F00LogP1_exact hBridge19
theorem q11EdgeS003G000082F00LogP3_exact : (q11EdgeS003G000082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082F00LogP3 := by
  have hBridge1 : q11EdgeS003G000082F00LogP3 = N3.frac (16027109005477317271490235246933863537795332968184024883980068241) (129482035530114696575628252683684875388099548146327556748186614931693954449) := rfl
  have hBridge2 : q11EdgeS003G000082F00LogP2 = N3.frac (6356774328055885337231746412707287189521761) (25594089173380472069758605757346853788785562191201) := rfl
  have hBridge3 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt4 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge8 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge10 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge9.trans hBridge8
  have hInt11 : (25594089173380472069758605757346853788785562191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129482035530114696575628252683684875388099548146327556748186614931693954449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6356774328055885337231746412707287189521761 : Int) * (2521264430411035909681 : Int) * (129482035530114696575628252683684875388099548146327556748186614931693954449 : Int) = (16027109005477317271490235246933863537795332968184024883980068241 : Int) * 25594089173380472069758605757346853788785562191201 * 5059060107705824843865649 := rfl
  have hBridge15 : (q11EdgeS003G000082F00LogP2 * (q11EdgeS003G000082F00LogY ^ 2)) = N3.frac (16027109005477317271490235246933863537795332968184024883980068241) (129482035530114696575628252683684875388099548146327556748186614931693954449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129482035530114696575628252683684875388099548146327556748186614931693954449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129482035530114696575628252683684875388099548146327556748186614931693954449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16027109005477317271490235246933863537795332968184024883980068241 : Int) * 129482035530114696575628252683684875388099548146327556748186614931693954449 = (16027109005477317271490235246933863537795332968184024883980068241 : Int) * 129482035530114696575628252683684875388099548146327556748186614931693954449 := rfl
  have hBridge19 : (q11EdgeS003G000082F00LogP2 * (q11EdgeS003G000082F00LogY ^ 2)) = q11EdgeS003G000082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F00LogY ^ 2) 2 q11EdgeS003G000082F00LogP2 q11EdgeS003G000082F00LogP3 q11EdgeS003G000082F00LogP2_exact hBridge19
theorem q11EdgeS003G000082F00LogP4_exact : (q11EdgeS003G000082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082F00LogP4 := by
  have hBridge1 : q11EdgeS003G000082F00LogP4 = N3.frac (40408579857830352538055899536725058391549483897990325245987633383804655463311892541121) (655057400614951496091620023671239548888022793711470597233115122713986126076386402195020516481822401) := rfl
  have hBridge2 : q11EdgeS003G000082F00LogP3 = N3.frac (16027109005477317271490235246933863537795332968184024883980068241) (129482035530114696575628252683684875388099548146327556748186614931693954449) := rfl
  have hBridge3 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt4 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge8 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge10 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge9.trans hBridge8
  have hInt11 : (129482035530114696575628252683684875388099548146327556748186614931693954449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (655057400614951496091620023671239548888022793711470597233115122713986126076386402195020516481822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16027109005477317271490235246933863537795332968184024883980068241 : Int) * (2521264430411035909681 : Int) * (655057400614951496091620023671239548888022793711470597233115122713986126076386402195020516481822401 : Int) = (40408579857830352538055899536725058391549483897990325245987633383804655463311892541121 : Int) * 129482035530114696575628252683684875388099548146327556748186614931693954449 * 5059060107705824843865649 := rfl
  have hBridge15 : (q11EdgeS003G000082F00LogP3 * (q11EdgeS003G000082F00LogY ^ 2)) = N3.frac (40408579857830352538055899536725058391549483897990325245987633383804655463311892541121) (655057400614951496091620023671239548888022793711470597233115122713986126076386402195020516481822401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (655057400614951496091620023671239548888022793711470597233115122713986126076386402195020516481822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (655057400614951496091620023671239548888022793711470597233115122713986126076386402195020516481822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40408579857830352538055899536725058391549483897990325245987633383804655463311892541121 : Int) * 655057400614951496091620023671239548888022793711470597233115122713986126076386402195020516481822401 = (40408579857830352538055899536725058391549483897990325245987633383804655463311892541121 : Int) * 655057400614951496091620023671239548888022793711470597233115122713986126076386402195020516481822401 := rfl
  have hBridge19 : (q11EdgeS003G000082F00LogP3 * (q11EdgeS003G000082F00LogY ^ 2)) = q11EdgeS003G000082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F00LogY ^ 2) 3 q11EdgeS003G000082F00LogP3 q11EdgeS003G000082F00LogP4 q11EdgeS003G000082F00LogP3_exact hBridge19
theorem q11EdgeS003G000082F00LogP5_exact : (q11EdgeS003G000082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082F00LogP5 := by
  have hBridge1 : q11EdgeS003G000082F00LogP5 = N3.frac (101880715078971502209341193460051102249593257180419140323976135415688802871241915431075879897695388934492401) (3313974763708574169129167305723978649483696045852655723972705461605457308299292746266368543368256723659335430611681122603249) := rfl
  have hBridge2 : q11EdgeS003G000082F00LogP4 = N3.frac (40408579857830352538055899536725058391549483897990325245987633383804655463311892541121) (655057400614951496091620023671239548888022793711470597233115122713986126076386402195020516481822401) := rfl
  have hBridge3 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt4 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge8 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge10 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge9.trans hBridge8
  have hInt11 : (655057400614951496091620023671239548888022793711470597233115122713986126076386402195020516481822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3313974763708574169129167305723978649483696045852655723972705461605457308299292746266368543368256723659335430611681122603249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40408579857830352538055899536725058391549483897990325245987633383804655463311892541121 : Int) * (2521264430411035909681 : Int) * (3313974763708574169129167305723978649483696045852655723972705461605457308299292746266368543368256723659335430611681122603249 : Int) = (101880715078971502209341193460051102249593257180419140323976135415688802871241915431075879897695388934492401 : Int) * 655057400614951496091620023671239548888022793711470597233115122713986126076386402195020516481822401 * 5059060107705824843865649 := rfl
  have hBridge15 : (q11EdgeS003G000082F00LogP4 * (q11EdgeS003G000082F00LogY ^ 2)) = N3.frac (101880715078971502209341193460051102249593257180419140323976135415688802871241915431075879897695388934492401) (3313974763708574169129167305723978649483696045852655723972705461605457308299292746266368543368256723659335430611681122603249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3313974763708574169129167305723978649483696045852655723972705461605457308299292746266368543368256723659335430611681122603249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3313974763708574169129167305723978649483696045852655723972705461605457308299292746266368543368256723659335430611681122603249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101880715078971502209341193460051102249593257180419140323976135415688802871241915431075879897695388934492401 : Int) * 3313974763708574169129167305723978649483696045852655723972705461605457308299292746266368543368256723659335430611681122603249 = (101880715078971502209341193460051102249593257180419140323976135415688802871241915431075879897695388934492401 : Int) * 3313974763708574169129167305723978649483696045852655723972705461605457308299292746266368543368256723659335430611681122603249 := rfl
  have hBridge19 : (q11EdgeS003G000082F00LogP4 * (q11EdgeS003G000082F00LogY ^ 2)) = q11EdgeS003G000082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F00LogY ^ 2) 4 q11EdgeS003G000082F00LogP4 q11EdgeS003G000082F00LogP5 q11EdgeS003G000082F00LogP4_exact hBridge19
theorem q11EdgeS003G000082F00LogP6_exact : (q11EdgeS003G000082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082F00LogP6 := by
  have hBridge1 : q11EdgeS003G000082F00LogP6 = N3.frac (256868223073452121905514189969067128833750774042741180967417072876368962504066599468826538040440568645838016152724615363016834081) (16765597525021884673061346647425866620138557593126651559726101283571580985432714891657511706630519880615241091497955455941880282988716128815286893601) := rfl
  have hBridge2 : q11EdgeS003G000082F00LogP5 = N3.frac (101880715078971502209341193460051102249593257180419140323976135415688802871241915431075879897695388934492401) (3313974763708574169129167305723978649483696045852655723972705461605457308299292746266368543368256723659335430611681122603249) := rfl
  have hBridge3 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hInt4 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge8 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge10 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge9.trans hBridge8
  have hInt11 : (3313974763708574169129167305723978649483696045852655723972705461605457308299292746266368543368256723659335430611681122603249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16765597525021884673061346647425866620138557593126651559726101283571580985432714891657511706630519880615241091497955455941880282988716128815286893601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101880715078971502209341193460051102249593257180419140323976135415688802871241915431075879897695388934492401 : Int) * (2521264430411035909681 : Int) * (16765597525021884673061346647425866620138557593126651559726101283571580985432714891657511706630519880615241091497955455941880282988716128815286893601 : Int) = (256868223073452121905514189969067128833750774042741180967417072876368962504066599468826538040440568645838016152724615363016834081 : Int) * 3313974763708574169129167305723978649483696045852655723972705461605457308299292746266368543368256723659335430611681122603249 * 5059060107705824843865649 := rfl
  have hBridge15 : (q11EdgeS003G000082F00LogP5 * (q11EdgeS003G000082F00LogY ^ 2)) = N3.frac (256868223073452121905514189969067128833750774042741180967417072876368962504066599468826538040440568645838016152724615363016834081) (16765597525021884673061346647425866620138557593126651559726101283571580985432714891657511706630519880615241091497955455941880282988716128815286893601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16765597525021884673061346647425866620138557593126651559726101283571580985432714891657511706630519880615241091497955455941880282988716128815286893601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16765597525021884673061346647425866620138557593126651559726101283571580985432714891657511706630519880615241091497955455941880282988716128815286893601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (256868223073452121905514189969067128833750774042741180967417072876368962504066599468826538040440568645838016152724615363016834081 : Int) * 16765597525021884673061346647425866620138557593126651559726101283571580985432714891657511706630519880615241091497955455941880282988716128815286893601 = (256868223073452121905514189969067128833750774042741180967417072876368962504066599468826538040440568645838016152724615363016834081 : Int) * 16765597525021884673061346647425866620138557593126651559726101283571580985432714891657511706630519880615241091497955455941880282988716128815286893601 := rfl
  have hBridge19 : (q11EdgeS003G000082F00LogP5 * (q11EdgeS003G000082F00LogY ^ 2)) = q11EdgeS003G000082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F00LogY ^ 2) 5 q11EdgeS003G000082F00LogP5 q11EdgeS003G000082F00LogP6 q11EdgeS003G000082F00LogP5_exact hBridge19
def q11EdgeS003G000082F00LogPositive : QI := ⟨((2335469563111 : Rat) / 1099511627776), ((2335469563113 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082F00LogPositive_exact : logPos q11EdgeS003G000082F00LogArgument q11EdgeS003G000082F00LogK = q11EdgeS003G000082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082F00LogArgument q11EdgeS003G000082F00LogK q11EdgeS003G000082F00LogDown q11EdgeS003G000082F00LogUp q11EdgeS003G000082F00LogY q11EdgeS003G000082F00LogH0 q11EdgeS003G000082F00LogP6 q11EdgeS003G000082F00LogPositive
    q11EdgeS003G000082F00LogDown_exact q11EdgeS003G000082F00LogUp_exact q11EdgeS003G000082F00LogY_exact q11EdgeS003G000082F00LogH0_exact q11EdgeS003G000082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F00LogDown = N3.frac (1149723821817) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082F00LogUp = N3.frac (574861910909) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G000082F00LogY = N3.frac (50212194041) (2249235449593) := rfl
  have hBridge7 : q11EdgeS003G000082F00LogH0 = N3.frac (11484830693580651319284323261655817677434877027367477402314754522980506477502356674414620785284658597655223059861282446602514092) (11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785) := rfl
  have hBridge8 : q11EdgeS003G000082F00LogP6 = N3.frac (256868223073452121905514189969067128833750774042741180967417072876368962504066599468826538040440568645838016152724615363016834081) (16765597525021884673061346647425866620138557593126651559726101283571580985432714891657511706630519880615241091497955455941880282988716128815286893601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1149723821817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149723821816 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2249235449593 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2249235449592 rfl
  have hInt15 : (0 : Int) * 2249235449593 ≤ (50212194041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50212194041 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G000082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50212194041 : Int) * (11484830693580651319284323261655817677434877027367477402314754522980506477502356674414620785284658597655223059861282446602514092 : Int) * (25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505 : Int) = (576678547314104277127067084863631932175877992439149042737711076665179584908805734370498398958145074925903007898892472751912658785940925772 : Int) * 2249235449593 * 11482922556250209496032564714333586020461006798879452083565424424462909573257049365812967002771009547479597267069475089820257785 := rfl
  have hBridge21 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogH0) = N3.frac (576678547314104277127067084863631932175877992439149042737711076665179584908805734370498398958145074925903007898892472751912658785940925772) (25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (576678547314104277127067084863631932175877992439149042737711076665179584908805734370498398958145074925903007898892472751912658785940925772 : Int) * (25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505 : Int) = (1153357094628208554254134169727263864351755984878298085475422153330359169817611468740996797916290149851806015797784945503825317571881851544 : Int) * 1 * 25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogH0)) = N3.frac (1153357094628208554254134169727263864351755984878298085475422153330359169817611468740996797916290149851806015797784945503825317571881851544) (25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16765597525021884673061346647425866620138557593126651559726101283571580985432714891657511706630519880615241091497955455941880282988716128815286893601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37709776286887886839777333842192942363484999935930748087531192112491179342567562462987869628438758102810946481883491889785722401585906991741702318579925589754393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50212194041 : Int) * (256868223073452121905514189969067128833750774042741180967417072876368962504066599468826538040440568645838016152724615363016834081 : Int) * (37709776286887886839777333842192942363484999935930748087531192112491179342567562462987869628438758102810946481883491889785722401585906991741702318579925589754393 : Int) = (12897917059931051340842865174605734460755039896068066206277442161844476348764045344115745658656869737973199074115100677444890928024673911321 : Int) * 2249235449593 * 16765597525021884673061346647425866620138557593126651559726101283571580985432714891657511706630519880615241091497955455941880282988716128815286893601 := rfl
  have hBridge31 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogP6) = N3.frac (12897917059931051340842865174605734460755039896068066206277442161844476348764045344115745658656869737973199074115100677444890928024673911321) (37709776286887886839777333842192942363484999935930748087531192112491179342567562462987869628438758102810946481883491889785722401585906991741702318579925589754393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2249235449593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (50212194041 : Int) * (50212194041 : Int) * (5059060107705824843865649 : Int) = (2521264430411035909681 : Int) * 2249235449593 * 2249235449593 := rfl
  have hBridge36 : (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) = N3.frac (2521264430411035909681) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G000082F00LogY ^ 2) = (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogY) := pow_two q11EdgeS003G000082F00LogY
  have hBridge38 : (q11EdgeS003G000082F00LogY ^ 2) = N3.frac (2521264430411035909681) (5059060107705824843865649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5059060107705824843865649 - (2521264430411035909681 : Int) * 1) * (5059060107705824843865649 : Int) = (5056538843275413807955968 : Int) * 1 * 5059060107705824843865649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G000082F00LogY ^ 2)) = N3.frac (5056538843275413807955968) (5059060107705824843865649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37709776286887886839777333842192942363484999935930748087531192112491179342567562462987869628438758102810946481883491889785722401585906991741702318579925589754393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5059060107705824843865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37690983009953685113968675283374565450607914239484318282945463929489201814370799828501659445943620197223892016779678067650720966325072890937852448369266158206976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5056538843275413807955968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12897917059931051340842865174605734460755039896068066206277442161844476348764045344115745658656869737973199074115100677444890928024673911321 : Int) * 5059060107705824843865649 * (37690983009953685113968675283374565450607914239484318282945463929489201814370799828501659445943620197223892016779678067650720966325072890937852448369266158206976 : Int) = (12897917059931051340842865174605734460755039896068066206277442161844476348764045344115745658656869737973199074115100677444890928024673911321 : Int) * 37709776286887886839777333842192942363484999935930748087531192112491179342567562462987869628438758102810946481883491889785722401585906991741702318579925589754393 * (5056538843275413807955968 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogP6) / ((1 : Rat) - (q11EdgeS003G000082F00LogY ^ 2))) = N3.frac (12897917059931051340842865174605734460755039896068066206277442161844476348764045344115745658656869737973199074115100677444890928024673911321) (37690983009953685113968675283374565450607914239484318282945463929489201814370799828501659445943620197223892016779678067650720966325072890937852448369266158206976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (37690983009953685113968675283374565450607914239484318282945463929489201814370799828501659445943620197223892016779678067650720966325072890937852448369266158206976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18845491504976842556984337641687282725303957119742159141472731964744600907185399914250829722971810098611946008389839033825360483162536445468926224184633079103488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12897917059931051340842865174605734460755039896068066206277442161844476348764045344115745658656869737973199074115100677444890928024673911321 : Int) * (18845491504976842556984337641687282725303957119742159141472731964744600907185399914250829722971810098611946008389839033825360483162536445468926224184633079103488 : Int) = (12897917059931051340842865174605734460755039896068066206277442161844476348764045344115745658656869737973199074115100677444890928024673911321 : Int) * 1 * 37690983009953685113968675283374565450607914239484318282945463929489201814370799828501659445943620197223892016779678067650720966325072890937852448369266158206976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogP6) / ((1 : Rat) - (q11EdgeS003G000082F00LogY ^ 2)))) = N3.frac (12897917059931051340842865174605734460755039896068066206277442161844476348764045344115745658656869737973199074115100677444890928024673911321) (18845491504976842556984337641687282725303957119742159141472731964744600907185399914250829722971810098611946008389839033825360483162536445468926224184633079103488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G000082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G000082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G000082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G000082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((574861910909 : Int) * 1099511627776 - (1149723821817 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G000082F00LogUp - q11EdgeS003G000082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1149723821817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1149723821817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1149723821817 : Int) = (1 : Int) * 1099511627776 * (1149723821817 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G000082F00LogUp - q11EdgeS003G000082F00LogDown) / q11EdgeS003G000082F00LogDown) = N3.frac (1) (1149723821817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18845491504976842556984337641687282725303957119742159141472731964744600907185399914250829722971810098611946008389839033825360483162536445468926224184633079103488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1153357094628208554254134169727263864351755984878298085475422153330359169817611468740996797916290149851806015797784945503825317571881851544 : Int) * 18845491504976842556984337641687282725303957119742159141472731964744600907185399914250829722971810098611946008389839033825360483162536445468926224184633079103488 - (12897917059931051340842865174605734460755039896068066206277442161844476348764045344115745658656869737973199074115100677444890928024673911321 : Int) * 25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505) * (7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880 : Int) = (323999719397489648187005911104932148487749006870849935662942210356202529937283514205627392178357199810419669975878085868137668951338128989064404863182645981075559 : Int) * 25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505 * 18845491504976842556984337641687282725303957119742159141472731964744600907185399914250829722971810098611946008389839033825360483162536445468926224184633079103488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogP6) / ((1 : Rat) - (q11EdgeS003G000082F00LogY ^ 2))))) = N3.frac (323999719397489648187005911104932148487749006870849935662942210356202529937283514205627392178357199810419669975878085868137668951338128989064404863182645981075559) (7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G000082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (691939757291420401042840003209076294826700543508599402376842671053568968702924629877716965040602387234268113444336703111912134744413045073083552962406514688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((323999719397489648187005911104932148487749006870849935662942210356202529937283514205627392178357199810419669975878085868137668951338128989064404863182645981075559 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880) * (691939757291420401042840003209076294826700543508599402376842671053568968702924629877716965040602387234268113444336703111912134744413045073083552962406514688000000000000000000000 : Int) = (1469747296742864507851051024344456789932107023243887715883283994263159226516941237153890881980541145288267145743486973238673873310090965592779040396279997130806641288071604635063 : Int) * 7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogP6) / ((1 : Rat) - (q11EdgeS003G000082F00LogY ^ 2))))) + ((q11EdgeS003G000082F00LogK : Rat) * L2.lo)) = N3.frac (1469747296742864507851051024344456789932107023243887715883283994263159226516941237153890881980541145288267145743486973238673873310090965592779040396279997130806641288071604635063) (691939757291420401042840003209076294826700543508599402376842671053568968702924629877716965040602387234268113444336703111912134744413045073083552962406514688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18845491504976842556984337641687282725303957119742159141472731964744600907185399914250829722971810098611946008389839033825360483162536445468926224184633079103488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1153357094628208554254134169727263864351755984878298085475422153330359169817611468740996797916290149851806015797784945503825317571881851544 : Int) * 18845491504976842556984337641687282725303957119742159141472731964744600907185399914250829722971810098611946008389839033825360483162536445468926224184633079103488 + (12897917059931051340842865174605734460755039896068066206277442161844476348764045344115745658656869737973199074115100677444890928024673911321 : Int) * 25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505) * (7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880 : Int) = (323999719397489648196937307241079058020198013055296351197723591076174940916117144670247638966905514725388794133043875566377032238406756510696970877761644892792729 : Int) * 25827796478449040788009243645012970964111552324403054135787778011786695681557723199670924360426925336351767438991584897218381576603633331505 * 18845491504976842556984337641687282725303957119742159141472731964744600907185399914250829722971810098611946008389839033825360483162536445468926224184633079103488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogP6) / ((1 : Rat) - (q11EdgeS003G000082F00LogY ^ 2))))) = N3.frac (323999719397489648196937307241079058020198013055296351197723591076174940916117144670247638966905514725388794133043875566377032238406756510696970877761644892792729) (7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1149723821817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((323999719397489648196937307241079058020198013055296351197723591076174940916117144670247638966905514725388794133043875566377032238406756510696970877761644892792729 : Int) * 1149723821817 + (1 : Int) * 7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880) * (7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880 : Int) = (323999719403800306540912139539010138291900856435159488303023724067362911746745084822009834962144318527849145331904086260194861634474907706661359793734736531433369 : Int) * 7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880 * 1149723821817 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogP6) / ((1 : Rat) - (q11EdgeS003G000082F00LogY ^ 2))))) + ((q11EdgeS003G000082F00LogUp - q11EdgeS003G000082F00LogDown) / q11EdgeS003G000082F00LogDown)) = N3.frac (323999719403800306540912139539010138291900856435159488303023724067362911746745084822009834962144318527849145331904086260194861634474907706661359793734736531433369) (7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G000082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (691939757291420401042840003209076294826700543508599402376842671053568968702924629877716965040602387234268113444336703111912134744413045073083552962406514688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((323999719403800306540912139539010138291900856435159488303023724067362911746745084822009834962144318527849145331904086260194861634474907706661359793734736531433369 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880) * (691939757291420401042840003209076294826700543508599402376842671053568968702924629877716965040602387234268113444336703111912134744413045073083552962406514688000000000000000000000 : Int) = (1469747296743466339132300334944959399467082910498646394718943744646961886087431366246647387644564187549237183555344048076926321422848366372661971751623321805877825426267906210377 : Int) * 7255514229416084384438969992049603849242023491100731269467001806426671349266378966986569443344146887965599213230088028022763786017576531505536596311083735454842880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogP6) / ((1 : Rat) - (q11EdgeS003G000082F00LogY ^ 2))))) + ((q11EdgeS003G000082F00LogUp - q11EdgeS003G000082F00LogDown) / q11EdgeS003G000082F00LogDown)) + ((q11EdgeS003G000082F00LogK : Rat) * L2.hi)) = N3.frac (1469747296743466339132300334944959399467082910498646394718943744646961886087431366246647387644564187549237183555344048076926321422848366372661971751623321805877825426267906210377) (691939757291420401042840003209076294826700543508599402376842671053568968702924629877716965040602387234268113444336703111912134744413045073083552962406514688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (691939757291420401042840003209076294826700543508599402376842671053568968702924629877716965040602387234268113444336703111912134744413045073083552962406514688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2335469563111 : Int) * 691939757291420401042840003209076294826700543508599402376842671053568968702924629877716965040602387234268113444336703111912134744413045073083552962406514688000000000000000000000 ≤ (1469747296742864507851051024344456789932107023243887715883283994263159226516941237153890881980541145288267145743486973238673873310090965592779040396279997130806641288071604635063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 597677208172292440030636151965733846673956992839746211712241441988944815140795360820583722966127657079566261946113527427220760584494954897907074798255284190939344342425574309888 rfl
  have hInt114 : (1469747296742864507851051024344456789932107023243887715883283994263159226516941237153890881980541145288267145743486973238673873310090965592779040396279997130806641288071604635063 : Int) * 1099511627776 < ((2335469563111 : Int)+1) * 691939757291420401042840003209076294826700543508599402376842671053568968702924629877716965040602387234268113444336703111912134744413045073083552962406514688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94262549119127961012203851243342448152743550668853190664601229064624153562129269057133242074474730154701851498223175684691374159918090175176478164151230497060655657574425690111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogP6) / ((1 : Rat) - (q11EdgeS003G000082F00LogY ^ 2))))) + ((q11EdgeS003G000082F00LogK : Rat) * L2.lo))) = N3.frac (2335469563111) 1099511627776 := root129_rdn_cert (2335469563111 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (691939757291420401042840003209076294826700543508599402376842671053568968702924629877716965040602387234268113444336703111912134744413045073083552962406514688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2335469563113 : Int)-1) * 691939757291420401042840003209076294826700543508599402376842671053568968702924629877716965040602387234268113444336703111912134744413045073083552962406514688000000000000000000000 < (1469747296743466339132300334944959399467082910498646394718943744646961886087431366246647387644564187549237183555344048076926321422848366372661971751623321805877825426267906210377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567457942573817204224232402293733752236823417990599348716101740042962699354950364406605715056330937124539737370577959990177549119975639056832310659032729962986626038914772631551 rfl
  have hInt118 : (1469747296743466339132300334944959399467082910498646394718943744646961886087431366246647387644564187549237183555344048076926321422848366372661971751623321805877825426267906210377 : Int) * 1099511627776 ≤ (2335469563113 : Int) * 691939757291420401042840003209076294826700543508599402376842671053568968702924629877716965040602387234268113444336703111912134744413045073083552962406514688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124481814717603196818607600915342542589877125518000053660740931010606269347974265471111249984271450109728376073758743121734585624437406016251242303373784725013373961085227368448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogP6) / ((1 : Rat) - (q11EdgeS003G000082F00LogY ^ 2))))) + ((q11EdgeS003G000082F00LogUp - q11EdgeS003G000082F00LogDown) / q11EdgeS003G000082F00LogDown)) + ((q11EdgeS003G000082F00LogK : Rat) * L2.hi))) = N3.frac (2335469563113) 1099511627776 := root129_rup_cert (2335469563113 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G000082F00LogPositive.lo = N3.frac (2335469563111) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G000082F00LogPositive.hi = N3.frac (2335469563113) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2335469563111 : Int) * 1099511627776 = (2335469563111 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogP6) / ((1 : Rat) - (q11EdgeS003G000082F00LogY ^ 2))))) + ((q11EdgeS003G000082F00LogK : Rat) * L2.lo))) = q11EdgeS003G000082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2335469563113 : Int) * 1099511627776 = (2335469563113 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082F00LogY * q11EdgeS003G000082F00LogP6) / ((1 : Rat) - (q11EdgeS003G000082F00LogY ^ 2))))) + ((q11EdgeS003G000082F00LogUp - q11EdgeS003G000082F00LogDown) / q11EdgeS003G000082F00LogDown)) + ((q11EdgeS003G000082F00LogK : Rat) * L2.hi))) = q11EdgeS003G000082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G000082F00LogValue : QI := ⟨((2335469563111 : Rat) / 1099511627776), ((2335469563113 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082F00LogValue_exact : logI q11EdgeS003G000082F00LogArgument = q11EdgeS003G000082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082F00LogArgument q11EdgeS003G000082F00LogK q11EdgeS003G000082F00LogPositive q11EdgeS003G000082F00LogValue q11EdgeS003G000082F00LogK_exact q11EdgeS003G000082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F00LogArgument = N3.frac (212742214981727686093380986922547472575673401) (25431383460590469848806464288075360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt7 : (0 : Int) * 25431383460590469848806464288075360025000000 < (212742214981727686093380986922547472575673401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212742214981727686093380986922547472575673400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082F00LogPositive.lo = N3.frac (2335469563111) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G000082F00LogPositive.hi = N3.frac (2335469563113) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G000082F00LogValue.lo = N3.frac (2335469563111) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G000082F00LogValue.hi = N3.frac (2335469563113) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2335469563111 : Int) * 1099511627776 = (2335469563111 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G000082F00LogPositive.lo = q11EdgeS003G000082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2335469563113 : Int) * 1099511627776 = (2335469563113 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G000082F00LogPositive.hi = q11EdgeS003G000082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082F00AtanMagnitude : Rat := ((14547025254210718014549 : Rat) / 1061259268550000000000)
def q11EdgeS003G000082F00AtanReduced : Rat := ((1061259268550000000000 : Rat) / 14547025254210718014549)
def q11EdgeS003G000082F00AtanRatio : Rat := ((1061259268550000000000 : Rat) / 14547025254210718014549)
def q11EdgeS003G000082F00AtanDown : Rat := ((80213437831 : Rat) / 1099511627776)
def q11EdgeS003G000082F00AtanUp : Rat := ((10026679729 : Rat) / 137438953472)
def q11EdgeS003G000082F00AtanIndex : Nat := 0
theorem q11EdgeS003G000082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082F00AtanArgument = q11EdgeS003G000082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082F00AtanArgument = N3.frac (14547025254210718014549) (1061259268550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (0 : Int) * 1061259268550000000000 ≤ (14547025254210718014549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14547025254210718014549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082F00AtanMagnitude = N3.frac (14547025254210718014549) (1061259268550000000000) := rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14547025254210718014549 : Int) * 1061259268550000000000 = (14547025254210718014549 : Int) * 1061259268550000000000 := rfl
  have hBridge11 : q11EdgeS003G000082F00AtanArgument = q11EdgeS003G000082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082F00AtanMagnitude = q11EdgeS003G000082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G000082F00AtanMagnitude = N3.frac (14547025254210718014549) (1061259268550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (1 : Int) * 1061259268550000000000 < (14547025254210718014549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13485765985660718014548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14547025254210718014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14547025254210718014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1061259268550000000000 * (14547025254210718014549 : Int) = (1061259268550000000000 : Int) * 1 * (14547025254210718014549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082F00AtanMagnitude) = N3.frac (1061259268550000000000) (14547025254210718014549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082F00AtanReduced = N3.frac (1061259268550000000000) (14547025254210718014549) := rfl
  have hInt14 : (14547025254210718014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14547025254210718014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1061259268550000000000 : Int) * 14547025254210718014549 = (1061259268550000000000 : Int) * 14547025254210718014549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082F00AtanMagnitude) = q11EdgeS003G000082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082F00AtanIndex_exact : atIdx q11EdgeS003G000082F00AtanReduced = q11EdgeS003G000082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G000082F00AtanReduced = N3.frac (1061259268550000000000) (14547025254210718014549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14547025254210718014549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14547025254210718014548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1061259268550000000000 : Int) * 8 < (1 : Int) * 14547025254210718014549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6056951105810718014548 rfl
  have hBridge13 : q11EdgeS003G000082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G000082F00AtanIndex]
theorem q11EdgeS003G000082F00AtanRatio_exact : (q11EdgeS003G000082F00AtanReduced - (q11EdgeS003G000082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082F00AtanReduced * ((q11EdgeS003G000082F00AtanIndex : Rat) / 4)) = q11EdgeS003G000082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G000082F00AtanReduced = N3.frac (1061259268550000000000) (14547025254210718014549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G000082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G000082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G000082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14547025254210718014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14547025254210718014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1061259268550000000000 : Int) * 1 - (0 : Int) * 14547025254210718014549) * (14547025254210718014549 : Int) = (1061259268550000000000 : Int) * 14547025254210718014549 * 1 := rfl
  have hBridge16 : (q11EdgeS003G000082F00AtanReduced - ((q11EdgeS003G000082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1061259268550000000000) (14547025254210718014549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14547025254210718014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061259268550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14547025254210718014549 * 1 := rfl
  have hBridge22 : (q11EdgeS003G000082F00AtanReduced * ((q11EdgeS003G000082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082F00AtanReduced * ((q11EdgeS003G000082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14547025254210718014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14547025254210718014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1061259268550000000000 : Int) * 1 * (14547025254210718014549 : Int) = (1061259268550000000000 : Int) * 14547025254210718014549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082F00AtanReduced - ((q11EdgeS003G000082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082F00AtanReduced * ((q11EdgeS003G000082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1061259268550000000000) (14547025254210718014549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082F00AtanRatio = N3.frac (1061259268550000000000) (14547025254210718014549) := rfl
  have hInt35 : (14547025254210718014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14547025254210718014549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1061259268550000000000 : Int) * 14547025254210718014549 = (1061259268550000000000 : Int) * 14547025254210718014549 := rfl
  have hBridge38 : ((q11EdgeS003G000082F00AtanReduced - ((q11EdgeS003G000082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082F00AtanReduced * ((q11EdgeS003G000082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082F00AtanDown_exact : rdn q11EdgeS003G000082F00AtanRatio = q11EdgeS003G000082F00AtanDown := by
  have hBridge1 : q11EdgeS003G000082F00AtanRatio = N3.frac (1061259268550000000000) (14547025254210718014549) := rfl
  have hInt2 : 0 < (14547025254210718014549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80213437831 : Int) * 14547025254210718014549 ≤ (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1159222810902034996781 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 < ((80213437831 : Int)+1) * 14547025254210718014549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13387802443308683017767 rfl
  have hBridge5 : (rdn q11EdgeS003G000082F00AtanRatio) = N3.frac (80213437831) 1099511627776 := root129_rdn_cert (80213437831 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80213437831 : Int) * 1099511627776 = (80213437831 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082F00AtanRatio) = q11EdgeS003G000082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082F00AtanUp_exact : rup q11EdgeS003G000082F00AtanRatio = q11EdgeS003G000082F00AtanUp := by
  have hBridge1 : q11EdgeS003G000082F00AtanRatio = N3.frac (1061259268550000000000) (14547025254210718014549) := rfl
  have hInt2 : 0 < (14547025254210718014549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80213437832 : Int)-1) * 14547025254210718014549 < (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159222810902034996780 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 ≤ (80213437832 : Int) * 14547025254210718014549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13387802443308683017768 rfl
  have hBridge5 : (rup q11EdgeS003G000082F00AtanRatio) = N3.frac (80213437832) 1099511627776 := root129_rup_cert (80213437832 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082F00AtanUp = N3.frac (10026679729) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80213437832 : Int) * 137438953472 = (10026679729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082F00AtanRatio) = q11EdgeS003G000082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082F00AtanH0 : Rat := ((8931672746519048923070905209783149273602645814684143003894020033100175760615192514168631466948436561008141948556422462762613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G000082F00AtanH1 : Rat := ((2459216662728373215582460888459731876559390923727696851186598730721891197581330174302887163118525307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G000082F00AtanH2 : Rat := ((1219789424758109368957760159079924568611852326507755512259650439069932287893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G000082F00AtanH3 : Rat := ((144092328404384369014567110944308480125860632753375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G000082F00AtanH4 : Rat := ((13240276255282911603906887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G000082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082F00AtanP1 : Rat := ((6434195608667701984561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G000082F00AtanP2 : Rat := ((41398873130598740017476365956362697882362721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G000082F00AtanP3 : Rat := ((266368447700689733178670114724064647741706792222295028931343950481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G000082F00AtanP4 : Rat := ((1713866696483410320943074603610348490803756473142058246926485850009722954201045410523841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G000082F00AtanP5 : Rat := ((11027353572355379926388779143673006056818666392258680587565277141755777369942328527066888474277977590304418801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G000082F00AtanP6 : Rat := ((70952149930475081602259566150717786487212454044470404512607880714384557248993023692044668771065189821325777871010571033555380131361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G000082F00AtanH6_exact : hsum (-q11EdgeS003G000082F00AtanDown ^ 2) 6 0 = q11EdgeS003G000082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80213437831 : Int) * (80213437831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00AtanDown ^ 2) = (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) := pow_two q11EdgeS003G000082F00AtanDown
  have hBridge8 : (q11EdgeS003G000082F00AtanDown ^ 2) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F00AtanDown ^ 2)) = N3.frac (-6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082F00AtanH5_exact : hsum (-q11EdgeS003G000082F00AtanDown ^ 2) 5 1 = q11EdgeS003G000082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80213437831 : Int) * (80213437831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00AtanDown ^ 2) = (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) := pow_two q11EdgeS003G000082F00AtanDown
  have hBridge8 : (q11EdgeS003G000082F00AtanDown ^ 2) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F00AtanDown ^ 2)) = N3.frac (-6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6434195608667701984561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH6)) = q11EdgeS003G000082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F00AtanDown ^ 2) 5 0 q11EdgeS003G000082F00AtanH6 q11EdgeS003G000082F00AtanH5 q11EdgeS003G000082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_91a4b9e4e6b90db0 : q11EdgeS003G000082F00AtanH4 = N3.frac (13240276255282911603906887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanH4_exact : hsum (-q11EdgeS003G000082F00AtanDown ^ 2) 4 2 = q11EdgeS003G000082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80213437831 : Int) * (80213437831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00AtanDown ^ 2) = (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) := pow_two q11EdgeS003G000082F00AtanDown
  have hBridge8 : (q11EdgeS003G000082F00AtanDown ^ 2) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F00AtanDown ^ 2)) = N3.frac (-6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F00AtanH4 = N3.frac (13240276255282911603906887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91a4b9e4e6b90db0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6434195608667701984561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6434195608667701984561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH5) = N3.frac (-6434195608667701984561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6434195608667701984561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13240276255282911603906887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH5)) = N3.frac (13240276255282911603906887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13240276255282911603906887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13240276255282911603906887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH5)) = q11EdgeS003G000082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F00AtanDown ^ 2) 4 1 q11EdgeS003G000082F00AtanH5 q11EdgeS003G000082F00AtanH4 q11EdgeS003G000082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_71a570014f88a649 : q11EdgeS003G000082F00AtanH3 = N3.frac (144092328404384369014567110944308480125860632753375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanH3_exact : hsum (-q11EdgeS003G000082F00AtanDown ^ 2) 3 3 = q11EdgeS003G000082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80213437831 : Int) * (80213437831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00AtanDown ^ 2) = (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) := pow_two q11EdgeS003G000082F00AtanDown
  have hBridge8 : (q11EdgeS003G000082F00AtanDown ^ 2) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F00AtanDown ^ 2)) = N3.frac (-6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F00AtanH3 = N3.frac (144092328404384369014567110944308480125860632753375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71a570014f88a649
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F00AtanH4 = N3.frac (13240276255282911603906887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91a4b9e4e6b90db0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6434195608667701984561 : Int) * (13240276255282911603906887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-85190527339288555371098213514791260010955571607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH4) = N3.frac (-85190527339288555371098213514791260010955571607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-85190527339288555371098213514791260010955571607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144092328404384369014567110944308480125860632753375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH4)) = N3.frac (144092328404384369014567110944308480125860632753375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144092328404384369014567110944308480125860632753375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144092328404384369014567110944308480125860632753375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH4)) = q11EdgeS003G000082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F00AtanDown ^ 2) 3 2 q11EdgeS003G000082F00AtanH4 q11EdgeS003G000082F00AtanH3 q11EdgeS003G000082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4945800db658885a : q11EdgeS003G000082F00AtanH2 = N3.frac (1219789424758109368957760159079924568611852326507755512259650439069932287893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanH2_exact : hsum (-q11EdgeS003G000082F00AtanDown ^ 2) 2 4 = q11EdgeS003G000082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80213437831 : Int) * (80213437831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00AtanDown ^ 2) = (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) := pow_two q11EdgeS003G000082F00AtanDown
  have hBridge8 : (q11EdgeS003G000082F00AtanDown ^ 2) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F00AtanDown ^ 2)) = N3.frac (-6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F00AtanH2 = N3.frac (1219789424758109368957760159079924568611852326507755512259650439069932287893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4945800db658885a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F00AtanH3 = N3.frac (144092328404384369014567110944308480125860632753375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71a570014f88a649
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6434195608667701984561 : Int) * (144092328404384369014567110944308480125860632753375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-927118226662194288693001786983592571318802805409685143724531685170643375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH3) = N3.frac (-927118226662194288693001786983592571318802805409685143724531685170643375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-927118226662194288693001786983592571318802805409685143724531685170643375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219789424758109368957760159079924568611852326507755512259650439069932287893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH3)) = N3.frac (1219789424758109368957760159079924568611852326507755512259650439069932287893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219789424758109368957760159079924568611852326507755512259650439069932287893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219789424758109368957760159079924568611852326507755512259650439069932287893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH3)) = q11EdgeS003G000082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F00AtanDown ^ 2) 2 3 q11EdgeS003G000082F00AtanH3 q11EdgeS003G000082F00AtanH2 q11EdgeS003G000082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64f0034d1531a092 : q11EdgeS003G000082F00AtanH1 = N3.frac (2459216662728373215582460888459731876559390923727696851186598730721891197581330174302887163118525307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanH1_exact : hsum (-q11EdgeS003G000082F00AtanDown ^ 2) 1 5 = q11EdgeS003G000082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80213437831 : Int) * (80213437831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00AtanDown ^ 2) = (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) := pow_two q11EdgeS003G000082F00AtanDown
  have hBridge8 : (q11EdgeS003G000082F00AtanDown ^ 2) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F00AtanDown ^ 2)) = N3.frac (-6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F00AtanH1 = N3.frac (2459216662728373215582460888459731876559390923727696851186598730721891197581330174302887163118525307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64f0034d1531a092
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F00AtanH2 = N3.frac (1219789424758109368957760159079924568611852326507755512259650439069932287893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4945800db658885a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6434195608667701984561 : Int) * (1219789424758109368957760159079924568611852326507755512259650439069932287893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7848363760277929583789182166100815806732799594237098102234326312772585695309660973634047293219973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH2) = N3.frac (-7848363760277929583789182166100815806732799594237098102234326312772585695309660973634047293219973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7848363760277929583789182166100815806732799594237098102234326312772585695309660973634047293219973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459216662728373215582460888459731876559390923727696851186598730721891197581330174302887163118525307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH2)) = N3.frac (2459216662728373215582460888459731876559390923727696851186598730721891197581330174302887163118525307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459216662728373215582460888459731876559390923727696851186598730721891197581330174302887163118525307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459216662728373215582460888459731876559390923727696851186598730721891197581330174302887163118525307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH2)) = q11EdgeS003G000082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F00AtanDown ^ 2) 1 4 q11EdgeS003G000082F00AtanH2 q11EdgeS003G000082F00AtanH1 q11EdgeS003G000082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e3b71518e71c74df : q11EdgeS003G000082F00AtanH0 = N3.frac (8931672746519048923070905209783149273602645814684143003894020033100175760615192514168631466948436561008141948556422462762613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanH0_exact : hsum (-q11EdgeS003G000082F00AtanDown ^ 2) 0 6 = q11EdgeS003G000082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80213437831 : Int) * (80213437831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F00AtanDown ^ 2) = (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) := pow_two q11EdgeS003G000082F00AtanDown
  have hBridge8 : (q11EdgeS003G000082F00AtanDown ^ 2) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F00AtanDown ^ 2)) = N3.frac (-6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F00AtanH0 = N3.frac (8931672746519048923070905209783149273602645814684143003894020033100175760615192514168631466948436561008141948556422462762613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e3b71518e71c74df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F00AtanH1 = N3.frac (2459216662728373215582460888459731876559390923727696851186598730721891197581330174302887163118525307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64f0034d1531a092
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6434195608667701984561 : Int) * (2459216662728373215582460888459731876559390923727696851186598730721891197581330174302887163118525307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-15823081052089340086854721207286870949784757469116468064214637313168249673162225223089682167241024917262542329147601785227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH1) = N3.frac (-15823081052089340086854721207286870949784757469116468064214637313168249673162225223089682167241024917262542329147601785227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-15823081052089340086854721207286870949784757469116468064214637313168249673162225223089682167241024917262542329147601785227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931672746519048923070905209783149273602645814684143003894020033100175760615192514168631466948436561008141948556422462762613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH1)) = N3.frac (8931672746519048923070905209783149273602645814684143003894020033100175760615192514168631466948436561008141948556422462762613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931672746519048923070905209783149273602645814684143003894020033100175760615192514168631466948436561008141948556422462762613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931672746519048923070905209783149273602645814684143003894020033100175760615192514168631466948436561008141948556422462762613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082F00AtanDown ^ 2)) * q11EdgeS003G000082F00AtanH1)) = q11EdgeS003G000082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F00AtanDown ^ 2) 0 5 q11EdgeS003G000082F00AtanH1 q11EdgeS003G000082F00AtanH0 q11EdgeS003G000082F00AtanH1_exact hBridge33
theorem q11EdgeS003G000082F00AtanP0_exact : (q11EdgeS003G000082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G000082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6bc6ddd426e458ce : q11EdgeS003G000082F00AtanP1 = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanP1_exact : (q11EdgeS003G000082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G000082F00AtanP1 = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6bc6ddd426e458ce
  have hBridge2 : q11EdgeS003G000082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80213437831 : Int) * (80213437831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F00AtanDown ^ 2) = (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) := pow_two q11EdgeS003G000082F00AtanDown
  have hBridge10 : (q11EdgeS003G000082F00AtanDown ^ 2) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6434195608667701984561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F00AtanP0 * (q11EdgeS003G000082F00AtanDown ^ 2)) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6434195608667701984561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6434195608667701984561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F00AtanP0 * (q11EdgeS003G000082F00AtanDown ^ 2)) = q11EdgeS003G000082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F00AtanDown ^ 2) 0 q11EdgeS003G000082F00AtanP0 q11EdgeS003G000082F00AtanP1 q11EdgeS003G000082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0bb3311feff090e6 : q11EdgeS003G000082F00AtanP2 = N3.frac (41398873130598740017476365956362697882362721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanP2_exact : (q11EdgeS003G000082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G000082F00AtanP2 = N3.frac (41398873130598740017476365956362697882362721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0bb3311feff090e6
  have hBridge2 : q11EdgeS003G000082F00AtanP1 = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6bc6ddd426e458ce
  have hBridge3 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80213437831 : Int) * (80213437831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F00AtanDown ^ 2) = (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) := pow_two q11EdgeS003G000082F00AtanDown
  have hBridge10 : (q11EdgeS003G000082F00AtanDown ^ 2) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6434195608667701984561 : Int) * (6434195608667701984561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (41398873130598740017476365956362697882362721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F00AtanP1 * (q11EdgeS003G000082F00AtanDown ^ 2)) = N3.frac (41398873130598740017476365956362697882362721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41398873130598740017476365956362697882362721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (41398873130598740017476365956362697882362721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F00AtanP1 * (q11EdgeS003G000082F00AtanDown ^ 2)) = q11EdgeS003G000082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F00AtanDown ^ 2) 1 q11EdgeS003G000082F00AtanP1 q11EdgeS003G000082F00AtanP2 q11EdgeS003G000082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4068d45d7b2c7068 : q11EdgeS003G000082F00AtanP3 = N3.frac (266368447700689733178670114724064647741706792222295028931343950481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanP3_exact : (q11EdgeS003G000082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G000082F00AtanP3 = N3.frac (266368447700689733178670114724064647741706792222295028931343950481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4068d45d7b2c7068
  have hBridge2 : q11EdgeS003G000082F00AtanP2 = N3.frac (41398873130598740017476365956362697882362721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0bb3311feff090e6
  have hBridge3 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80213437831 : Int) * (80213437831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F00AtanDown ^ 2) = (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) := pow_two q11EdgeS003G000082F00AtanDown
  have hBridge10 : (q11EdgeS003G000082F00AtanDown ^ 2) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41398873130598740017476365956362697882362721 : Int) * (6434195608667701984561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (266368447700689733178670114724064647741706792222295028931343950481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F00AtanP2 * (q11EdgeS003G000082F00AtanDown ^ 2)) = N3.frac (266368447700689733178670114724064647741706792222295028931343950481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (266368447700689733178670114724064647741706792222295028931343950481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (266368447700689733178670114724064647741706792222295028931343950481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F00AtanP2 * (q11EdgeS003G000082F00AtanDown ^ 2)) = q11EdgeS003G000082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F00AtanDown ^ 2) 2 q11EdgeS003G000082F00AtanP2 q11EdgeS003G000082F00AtanP3 q11EdgeS003G000082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e51732dfe50f361c : q11EdgeS003G000082F00AtanP4 = N3.frac (1713866696483410320943074603610348490803756473142058246926485850009722954201045410523841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanP4_exact : (q11EdgeS003G000082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G000082F00AtanP4 = N3.frac (1713866696483410320943074603610348490803756473142058246926485850009722954201045410523841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e51732dfe50f361c
  have hBridge2 : q11EdgeS003G000082F00AtanP3 = N3.frac (266368447700689733178670114724064647741706792222295028931343950481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4068d45d7b2c7068
  have hBridge3 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80213437831 : Int) * (80213437831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F00AtanDown ^ 2) = (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) := pow_two q11EdgeS003G000082F00AtanDown
  have hBridge10 : (q11EdgeS003G000082F00AtanDown ^ 2) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (266368447700689733178670114724064647741706792222295028931343950481 : Int) * (6434195608667701984561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1713866696483410320943074603610348490803756473142058246926485850009722954201045410523841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F00AtanP3 * (q11EdgeS003G000082F00AtanDown ^ 2)) = N3.frac (1713866696483410320943074603610348490803756473142058246926485850009722954201045410523841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1713866696483410320943074603610348490803756473142058246926485850009722954201045410523841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1713866696483410320943074603610348490803756473142058246926485850009722954201045410523841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F00AtanP3 * (q11EdgeS003G000082F00AtanDown ^ 2)) = q11EdgeS003G000082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F00AtanDown ^ 2) 3 q11EdgeS003G000082F00AtanP3 q11EdgeS003G000082F00AtanP4 q11EdgeS003G000082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7df90fb587423c18 : q11EdgeS003G000082F00AtanP5 = N3.frac (11027353572355379926388779143673006056818666392258680587565277141755777369942328527066888474277977590304418801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanP5_exact : (q11EdgeS003G000082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G000082F00AtanP5 = N3.frac (11027353572355379926388779143673006056818666392258680587565277141755777369942328527066888474277977590304418801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7df90fb587423c18
  have hBridge2 : q11EdgeS003G000082F00AtanP4 = N3.frac (1713866696483410320943074603610348490803756473142058246926485850009722954201045410523841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e51732dfe50f361c
  have hBridge3 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80213437831 : Int) * (80213437831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F00AtanDown ^ 2) = (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) := pow_two q11EdgeS003G000082F00AtanDown
  have hBridge10 : (q11EdgeS003G000082F00AtanDown ^ 2) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1713866696483410320943074603610348490803756473142058246926485850009722954201045410523841 : Int) * (6434195608667701984561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11027353572355379926388779143673006056818666392258680587565277141755777369942328527066888474277977590304418801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F00AtanP4 * (q11EdgeS003G000082F00AtanDown ^ 2)) = N3.frac (11027353572355379926388779143673006056818666392258680587565277141755777369942328527066888474277977590304418801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11027353572355379926388779143673006056818666392258680587565277141755777369942328527066888474277977590304418801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11027353572355379926388779143673006056818666392258680587565277141755777369942328527066888474277977590304418801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F00AtanP4 * (q11EdgeS003G000082F00AtanDown ^ 2)) = q11EdgeS003G000082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F00AtanDown ^ 2) 4 q11EdgeS003G000082F00AtanP4 q11EdgeS003G000082F00AtanP5 q11EdgeS003G000082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1a8be17e1a7d1f27 : q11EdgeS003G000082F00AtanP6 = N3.frac (70952149930475081602259566150717786487212454044470404512607880714384557248993023692044668771065189821325777871010571033555380131361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanP6_exact : (q11EdgeS003G000082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G000082F00AtanP6 = N3.frac (70952149930475081602259566150717786487212454044470404512607880714384557248993023692044668771065189821325777871010571033555380131361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a8be17e1a7d1f27
  have hBridge2 : q11EdgeS003G000082F00AtanP5 = N3.frac (11027353572355379926388779143673006056818666392258680587565277141755777369942328527066888474277977590304418801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7df90fb587423c18
  have hBridge3 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80213437831 : Int) * (80213437831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6434195608667701984561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F00AtanDown ^ 2) = (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanDown) := pow_two q11EdgeS003G000082F00AtanDown
  have hBridge10 : (q11EdgeS003G000082F00AtanDown ^ 2) = N3.frac (6434195608667701984561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11027353572355379926388779143673006056818666392258680587565277141755777369942328527066888474277977590304418801 : Int) * (6434195608667701984561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (70952149930475081602259566150717786487212454044470404512607880714384557248993023692044668771065189821325777871010571033555380131361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F00AtanP5 * (q11EdgeS003G000082F00AtanDown ^ 2)) = N3.frac (70952149930475081602259566150717786487212454044470404512607880714384557248993023692044668771065189821325777871010571033555380131361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70952149930475081602259566150717786487212454044470404512607880714384557248993023692044668771065189821325777871010571033555380131361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (70952149930475081602259566150717786487212454044470404512607880714384557248993023692044668771065189821325777871010571033555380131361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F00AtanP5 * (q11EdgeS003G000082F00AtanDown ^ 2)) = q11EdgeS003G000082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F00AtanDown ^ 2) 5 q11EdgeS003G000082F00AtanP5 q11EdgeS003G000082F00AtanP6 q11EdgeS003G000082F00AtanP5_exact hBridge19
def q11EdgeS003G000082F00AtanSeries : QI := ⟨((11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249 : Rat) / (45045 * 2 ^ 520)), ((11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G000082F00AtanShifted : QI := ⟨((11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249 : Rat) / (45045 * 2 ^ 520)), ((11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G000082F00AtanPositive : QI := ⟨((4417514781240207754536897479201867122947576052349378662465885517777458170319196614655113640972394689542087690292893884800685665129974213429662522781392710399116314543353030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4417514781242890604517080263178703899460036987379680251542807871040778319315851883485280496436097465938087255439351096226670307779952802057367132534003399051286371702031718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G000082F00AtanValue : QI := ⟨((1647037240743 : Rat) / 1099511627776), ((1647037240745 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7ac64374a93eaf26 : q11EdgeS003G000082F00AtanSeries.lo = N3.frac (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92de2a0d7841ff75 : q11EdgeS003G000082F00AtanSeries.hi = N3.frac (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanSeries_exact : atser q11EdgeS003G000082F00AtanRatio = q11EdgeS003G000082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082F00AtanRatio q11EdgeS003G000082F00AtanDown q11EdgeS003G000082F00AtanUp q11EdgeS003G000082F00AtanH0 q11EdgeS003G000082F00AtanP6 q11EdgeS003G000082F00AtanSeries
    q11EdgeS003G000082F00AtanDown_exact q11EdgeS003G000082F00AtanUp_exact q11EdgeS003G000082F00AtanH0_exact q11EdgeS003G000082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F00AtanDown = N3.frac (80213437831) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082F00AtanUp = N3.frac (10026679729) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G000082F00AtanH0 = N3.frac (8931672746519048923070905209783149273602645814684143003894020033100175760615192514168631466948436561008141948556422462762613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e3b71518e71c74df
  have hBridge7 : q11EdgeS003G000082F00AtanP6 = N3.frac (70952149930475081602259566150717786487212454044470404512607880714384557248993023692044668771065189821325777871010571033555380131361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a8be17e1a7d1f27
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (80213437831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80213437831 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G000082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (80213437831 : Int) * (8931672746519048923070905209783149273602645814684143003894020033100175760615192514168631466948436561008141948556422462762613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (716440176579742752447995556649834657249518639453278851744366566837749510569279883049362106824418747369074032875353793412580770386612403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanH0) = N3.frac (716440176579742752447995556649834657249518639453278851744366566837749510569279883049362106824418747369074032875353793412580770386612403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (80213437831 : Int) * (70952149930475081602259566150717786487212454044470404512607880714384557248993023692044668771065189821325777871010571033555380131361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5691315867423953930397499578555633142417948058985071301691494095363949550318562293274535127742824775381129281254021976743903899062498186917991 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanP6) = N3.frac (5691315867423953930397499578555633142417948058985071301691494095363949550318562293274535127742824775381129281254021976743903899062498186917991) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5691315867423953930397499578555633142417948058985071301691494095363949550318562293274535127742824775381129281254021976743903899062498186917991 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5691315867423953930397499578555633142417948058985071301691494095363949550318562293274535127742824775381129281254021976743903899062498186917991 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanP6) / (13 : Rat)) = N3.frac (5691315867423953930397499578555633142417948058985071301691494095363949550318562293274535127742824775381129281254021976743903899062498186917991) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((716440176579742752447995556649834657249518639453278851744366566837749510569279883049362106824418747369074032875353793412580770386612403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5691315867423953930397499578555633142417948058985071301691494095363949550318562293274535127742824775381129281254021976743903899062498186917991 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanH0) - ((q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanP6) / (13 : Rat))) = N3.frac (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((716440176579742752447995556649834657249518639453278851744366566837749510569279883049362106824418747369074032875353793412580770386612403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5691315867423953930397499578555633142417948058985071301691494095363949550318562293274535127742824775381129281254021976743903899062498186917991 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11259599359794716803920281091684445460922460913357288601609630149789412405386356860452057499981764907248234302306278751692452737004322921610428432849777460750879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanH0) + ((q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanP6) / (13 : Rat))) = N3.frac (11259599359794716803920281091684445460922460913357288601609630149789412405386356860452057499981764907248234302306278751692452737004322921610428432849777460750879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10026679729 : Int) * 1099511627776 - (80213437831 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G000082F00AtanUp - q11EdgeS003G000082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11259599359794716803920281091684445460922460913357288601609630149789412405386356860452057499981764907248234302306278751692452737004322921610428432849777460750879 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanH0) + ((q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G000082F00AtanUp - q11EdgeS003G000082F00AtanDown)) = N3.frac (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G000082F00AtanSeries.lo = N3.frac (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ac64374a93eaf26
  have hBridge52 : q11EdgeS003G000082F00AtanSeries.hi = N3.frac (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92de2a0d7841ff75
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanH0) - ((q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanP6) / (13 : Rat))) = q11EdgeS003G000082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanH0) + ((q11EdgeS003G000082F00AtanDown * q11EdgeS003G000082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G000082F00AtanUp - q11EdgeS003G000082F00AtanDown)) = q11EdgeS003G000082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_628cd158746d14c5 : q11EdgeS003G000082F00AtanShifted.lo = N3.frac (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f53a91895c47e63 : q11EdgeS003G000082F00AtanShifted.hi = N3.frac (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanShifted_exact : atanS q11EdgeS003G000082F00AtanReduced = q11EdgeS003G000082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082F00AtanReduced q11EdgeS003G000082F00AtanRatio q11EdgeS003G000082F00AtanIndex q11EdgeS003G000082F00AtanSeries q11EdgeS003G000082F00AtanShifted
    q11EdgeS003G000082F00AtanIndex_exact q11EdgeS003G000082F00AtanRatio_exact q11EdgeS003G000082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F00AtanSeries.lo = N3.frac (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ac64374a93eaf26
  have hBridge5 : q11EdgeS003G000082F00AtanSeries.hi = N3.frac (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92de2a0d7841ff75
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G000082F00AtanSeries.lo) = N3.frac (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G000082F00AtanSeries.hi) = N3.frac (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G000082F00AtanShifted.lo = N3.frac (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_628cd158746d14c5
  have hBridge17 : q11EdgeS003G000082F00AtanShifted.hi = N3.frac (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f53a91895c47e63
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G000082F00AtanSeries.lo) = q11EdgeS003G000082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G000082F00AtanSeries.hi) = q11EdgeS003G000082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G000082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_04ecb11897c105a1 : q11EdgeS003G000082F00AtanPositive.lo = N3.frac (4417514781240207754536897479201867122947576052349378662465885517777458170319196614655113640972394689542087690292893884800685665129974213429662522781392710399116314543353030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47a4070762ad7957 : q11EdgeS003G000082F00AtanPositive.hi = N3.frac (4417514781242890604517080263178703899460036987379680251542807871040778319315851883485280496436097465938087255439351096226670307779952802057367132534003399051286371702031718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F00AtanPositive_exact : atanP q11EdgeS003G000082F00AtanMagnitude = q11EdgeS003G000082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082F00AtanMagnitude q11EdgeS003G000082F00AtanReduced q11EdgeS003G000082F00AtanShifted q11EdgeS003G000082F00AtanPositive
    q11EdgeS003G000082F00AtanReduced_exact q11EdgeS003G000082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F00AtanMagnitude = N3.frac (14547025254210718014549) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (1 : Int) * 1061259268550000000000 < (14547025254210718014549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13485765985660718014548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082F00AtanShifted.lo = N3.frac (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_628cd158746d14c5
  have hBridge24 : q11EdgeS003G000082F00AtanShifted.hi = N3.frac (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f53a91895c47e63
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11259599359935335967369264961747029508138494089599734204945973775279863130632681730427193842340084095660729298147173155804816498332648375674901973661399301728799 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4417514781240207754536897479201867122947576052349378662465885517777458170319196614655113640972394689542087690292893884800685665129974213429662522781392710399116314543353030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082F00AtanShifted.hi) = N3.frac (4417514781240207754536897479201867122947576052349378662465885517777458170319196614655113640972394689542087690292893884800685665129974213429662522781392710399116314543353030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11259599359794677363101319843683707806250381522819611645229581383245291683332275988281673792345072514719799044530585360466533646632024086356407929737342119073249 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4417514781242890604517080263178703899460036987379680251542807871040778319315851883485280496436097465938087255439351096226670307779952802057367132534003399051286371702031718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082F00AtanShifted.lo) = N3.frac (4417514781242890604517080263178703899460036987379680251542807871040778319315851883485280496436097465938087255439351096226670307779952802057367132534003399051286371702031718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082F00AtanPositive.lo = N3.frac (4417514781240207754536897479201867122947576052349378662465885517777458170319196614655113640972394689542087690292893884800685665129974213429662522781392710399116314543353030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04ecb11897c105a1
  have hBridge46 : q11EdgeS003G000082F00AtanPositive.hi = N3.frac (4417514781242890604517080263178703899460036987379680251542807871040778319315851883485280496436097465938087255439351096226670307779952802057367132534003399051286371702031718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47a4070762ad7957
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4417514781240207754536897479201867122947576052349378662465885517777458170319196614655113640972394689542087690292893884800685665129974213429662522781392710399116314543353030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4417514781240207754536897479201867122947576052349378662465885517777458170319196614655113640972394689542087690292893884800685665129974213429662522781392710399116314543353030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082F00AtanShifted.hi) = q11EdgeS003G000082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4417514781242890604517080263178703899460036987379680251542807871040778319315851883485280496436097465938087255439351096226670307779952802057367132534003399051286371702031718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4417514781242890604517080263178703899460036987379680251542807871040778319315851883485280496436097465938087255439351096226670307779952802057367132534003399051286371702031718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082F00AtanShifted.lo) = q11EdgeS003G000082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082F00AtanValue_exact : atanI q11EdgeS003G000082F00AtanArgument = q11EdgeS003G000082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082F00AtanArgument q11EdgeS003G000082F00AtanMagnitude q11EdgeS003G000082F00AtanPositive q11EdgeS003G000082F00AtanValue
    q11EdgeS003G000082F00AtanMagnitude_exact q11EdgeS003G000082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F00AtanArgument = N3.frac (14547025254210718014549) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (0 : Int) * 1061259268550000000000 ≤ (14547025254210718014549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14547025254210718014549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082F00AtanPositive.lo = N3.frac (4417514781240207754536897479201867122947576052349378662465885517777458170319196614655113640972394689542087690292893884800685665129974213429662522781392710399116314543353030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04ecb11897c105a1
  have hBridge10 : q11EdgeS003G000082F00AtanPositive.hi = N3.frac (4417514781242890604517080263178703899460036987379680251542807871040778319315851883485280496436097465938087255439351096226670307779952802057367132534003399051286371702031718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47a4070762ad7957
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1647037240743 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4417514781240207754536897479201867122947576052349378662465885517777458170319196614655113640972394689542087690292893884800685665129974213429662522781392710399116314543353030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1746754099153861740675729190604987769591150577503353529238575116279603786942357241889349854449667017199285808199615096779900657467449952148841773476178704320112748749737951232 rfl
  have hInt13 : (4417514781240207754536897479201867122947576052349378662465885517777458170319196614655113640972394689542087690292893884800685665129974213429662522781392710399116314543353030557 : Int) * 1099511627776 < ((1647037240743 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1202243499499772470019153407266996306640822241776843539606922077238203150238614064604988171726740037977948005530903771192303168954738198452901897029090134079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G000082F00AtanPositive.lo) = N3.frac (1647037240743) 1099511627776 := root129_rdn_cert (1647037240743 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1647037240745 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4417514781242890604517080263178703899460036987379680251542807871040778319315851883485280496436097465938087255439351096226670307779952802057367132534003399051286371702031718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1747581249289809682364021415409650716137057848389514373306720500293084660745020479974170787689292610791376368987256812463329024639839321138921048534740887225878453218101428223 rfl
  have hInt17 : (4417514781242890604517080263178703899460036987379680251542807871040778319315851883485280496436097465938087255439351096226670307779952802057367132534003399051286371702031718499 : Int) * 1099511627776 ≤ (1647037240745 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1201416349363824528330861182462333360094914970890682695538776693224722276435950826520167238487114444385857444743262055508874801782348829462822621970527951174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G000082F00AtanPositive.hi) = N3.frac (1647037240745) 1099511627776 := root129_rup_cert (1647037240745 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082F00AtanValue.lo = N3.frac (1647037240743) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G000082F00AtanValue.hi = N3.frac (1647037240745) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1647037240743 : Int) * 1099511627776 = (1647037240743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082F00AtanPositive.lo) = q11EdgeS003G000082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1647037240745 : Int) * 1099511627776 = (1647037240745 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082F00AtanPositive.hi) = q11EdgeS003G000082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082F00 : EV := ⟨⟨((135851802523 : Rat) / 274877906944), ((33962950631 : Rat) / 68719476736)⟩, ⟨((2335469563111 : Rat) / 2199023255552), ((2335469563113 : Rat) / 2199023255552)⟩, ⟨((1647037240743 : Rat) / 1099511627776), ((1647037240745 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G000082F00AtU_exact : edge q11EdgeS003G000082F00U q11EdgeS003G000082Y = q11EdgeS003G000082F00 := by
  refine q11Edge082_exact q11EdgeS003G000082F00U q11EdgeS003G000082Y q11EdgeS003G000082F00LogArgument q11EdgeS003G000082F00AtanArgument q11EdgeS003G000082F00LogValue q11EdgeS003G000082F00AtanValue q11EdgeS003G000082F00
    q11EdgeS003G000082F00LogArgument_exact q11EdgeS003G000082F00AtanArgument_exact q11EdgeS003G000082F00LogValue_exact q11EdgeS003G000082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F00U = N3.frac (14547025254210718014549) (5042953842797936005000) := rfl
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
  have hInt18 : (0 : Int) * 5042953842797936005000 ≤ (14547025254210718014549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14547025254210718014549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082F00LogValue.lo = N3.frac (2335469563111) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G000082F00LogValue.hi = N3.frac (2335469563113) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2335469563111 : Int) * (2199023255552 : Int) = (2335469563111 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.lo) = N3.frac (2335469563111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2335469563113 : Int) * (2199023255552 : Int) = (2335469563113 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.hi) = N3.frac (2335469563113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082F00AtanValue.lo = N3.frac (1647037240743) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G000082F00AtanValue.hi = N3.frac (1647037240745) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2335469563111 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (136446307559 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.lo) - (1 : Rat)) = N3.frac (136446307559) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14547025254210718014549 : Int) * (136446307559 : Int) * (11089572776987986062221256949760000 : Int) = (1984887881904575790007374690675891 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.lo) - (1 : Rat))) = N3.frac (1984887881904575790007374690675891) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (1647037240743 : Int) * (8663728732021864111110356992 : Int) = (2731146152164885060207265625 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082F00AtanValue.lo) = N3.frac (2731146152164885060207265625) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1984887881904575790007374690675891 : Int) * 8663728732021864111110356992 + (2731146152164885060207265625 : Int) * 11089572776987986062221256949760000) * (11089572776987986062221256949760000 : Int) = (5480754956675628667072674690675891 : Int) * 11089572776987986062221256949760000 * 8663728732021864111110356992 := rfl
  have hBridge57 : ((q11EdgeS003G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F00AtanValue.lo)) = N3.frac (5480754956675628667072674690675891) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2335469563113 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (136446307561 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.hi) - (1 : Rat)) = N3.frac (136446307561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (270477384804585025907835535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14547025254210718014549 : Int) * (136446307561 : Int) * (270477384804585025907835535360000 : Int) = (48411899559357800988190149431829 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.hi) - (1 : Rat))) = N3.frac (48411899559357800988190149431829) (270477384804585025907835535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (1647037240745 : Int) * (8663728732021864111110356992 : Int) = (2731146152168201495421484375 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082F00AtanValue.hi) = N3.frac (2731146152168201495421484375) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (270477384804585025907835535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((48411899559357800988190149431829 : Int) * 8663728732021864111110356992 + (2731146152168201495421484375 : Int) * 270477384804585025907835535360000) * (11089572776987986062221256949760000 : Int) = (5480754956708967754655296126704989 : Int) * 270477384804585025907835535360000 * 8663728732021864111110356992 := rfl
  have hBridge77 : ((q11EdgeS003G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F00AtanValue.hi)) = N3.frac (5480754956708967754655296126704989) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11089572776987986062221256949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (543407210092 : Int) * 11089572776987986062221256949760000 ≤ (5480754956675628667072674690675891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566428287771362548618794071228416 rfl
  have hInt80 : (5480754956675628667072674690675891 : Int) * 1099511627776 < ((543407210092 : Int)+1) * 11089572776987986062221256949760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10523144489216623513602462878531583 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F00AtanValue.lo))) = N3.frac (543407210092) 1099511627776 := root129_rdn_cert (543407210092 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11089572776987986062221256949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((543407210096 : Int)-1) * 11089572776987986062221256949760000 < (5480754956708967754655296126704989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3954424413342128379499218902974463 rfl
  have hInt84 : (5480754956708967754655296126704989 : Int) * 1099511627776 ≤ (543407210096 : Int) * 11089572776987986062221256949760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7135148363645857682722038046785536 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F00AtanValue.hi))) = N3.frac (543407210096) 1099511627776 := root129_rup_cert (543407210096 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082F00.g.lo = N3.frac (135851802523) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (543407210092 : Int) * 274877906944 = (135851802523 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F00AtanValue.lo))) = q11EdgeS003G000082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082F00.g.hi = N3.frac (33962950631) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (543407210096 : Int) * 68719476736 = (33962950631 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F00AtanValue.hi))) = q11EdgeS003G000082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082F00.l.lo = N3.frac (2335469563111) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2335469563111 : Int) * 2199023255552 = (2335469563111 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.lo) = q11EdgeS003G000082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082F00.l.hi = N3.frac (2335469563113) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2335469563113 : Int) * 2199023255552 = (2335469563113 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F00LogValue.hi) = q11EdgeS003G000082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082F00.a.lo = N3.frac (1647037240743) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1647037240743 : Int) * 1099511627776 = (1647037240743 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G000082F00AtanValue.lo = q11EdgeS003G000082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082F00.a.hi = N3.frac (1647037240745) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1647037240745 : Int) * 1099511627776 = (1647037240745 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G000082F00AtanValue.hi = q11EdgeS003G000082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082F00_exact : edge (q11EdgeS003G000082X + frequencyEdge 0) q11EdgeS003G000082Y = q11EdgeS003G000082F00 := by
  rw [q11EdgeS003G000082F00U_exact]
  exact q11EdgeS003G000082F00AtU_exact

end Li2Lean.P0.Q11Data
end
