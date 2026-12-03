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
def q11EdgeS003G000082F01U : Rat := ((19589979097008654019549 : Rat) / 5042953842797936005000)
def q11EdgeS003G000082F01LogArgument : Rat := ((384893552256319280552242453626560354474163401 : Rat) / 25431383460590469848806464288075360025000000)
def q11EdgeS003G000082F01AtanArgument : Rat := ((19589979097008654019549 : Rat) / 1061259268550000000000)
theorem q11EdgeS003G000082F01U_exact : q11EdgeS003G000082X + frequencyEdge 1 = q11EdgeS003G000082F01U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 2 + (3 : Int) * 5042953842797936005000) * (5042953842797936005000 : Int) = (19589979097008654019549 : Int) * 5042953842797936005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G000082X + frequencyEdge 1) = N3.frac (19589979097008654019549) (5042953842797936005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082F01U = N3.frac (19589979097008654019549) (5042953842797936005000) := rfl
  have hInt9 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19589979097008654019549 : Int) * 5042953842797936005000 = (19589979097008654019549 : Int) * 5042953842797936005000 := rfl
  have hBridge12 : (q11EdgeS003G000082X + frequencyEdge 1) = q11EdgeS003G000082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082F01LogArgument_exact : q11EdgeS003G000082F01U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082F01LogArgument := by
  have hBridge1 : q11EdgeS003G000082F01U = N3.frac (19589979097008654019549) (5042953842797936005000) := rfl
  have hInt2 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19589979097008654019549 : Int) * (19589979097008654019549 : Int) * (25431383460590469848806464288075360025000000 : Int) = (383767281021235999533139953626560354474163401 : Int) * 5042953842797936005000 * 5042953842797936005000 := rfl
  have hBridge6 : (q11EdgeS003G000082F01U * q11EdgeS003G000082F01U) = N3.frac (383767281021235999533139953626560354474163401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01U ^ 2) = (q11EdgeS003G000082F01U * q11EdgeS003G000082F01U) := pow_two q11EdgeS003G000082F01U
  have hBridge8 : (q11EdgeS003G000082F01U ^ 2) = N3.frac (383767281021235999533139953626560354474163401) (25431383460590469848806464288075360025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((383767281021235999533139953626560354474163401 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 25431383460590469848806464288075360025000000) * (25431383460590469848806464288075360025000000 : Int) = (384893552256319280552242453626560354474163401 : Int) * 25431383460590469848806464288075360025000000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082F01U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (384893552256319280552242453626560354474163401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082F01LogArgument = N3.frac (384893552256319280552242453626560354474163401) (25431383460590469848806464288075360025000000) := rfl
  have hInt23 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384893552256319280552242453626560354474163401 : Int) * 25431383460590469848806464288075360025000000 = (384893552256319280552242453626560354474163401 : Int) * 25431383460590469848806464288075360025000000 := rfl
  have hBridge26 : ((q11EdgeS003G000082F01U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082F01AtanArgument_exact : q11EdgeS003G000082F01U / q11EdgeS003G000082Y = q11EdgeS003G000082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G000082F01U = N3.frac (19589979097008654019549) (5042953842797936005000) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19589979097008654019549 : Int) * 1008590768559587201 * (1061259268550000000000 : Int) = (19589979097008654019549 : Int) * 5042953842797936005000 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082F01U / q11EdgeS003G000082Y) = N3.frac (19589979097008654019549) (1061259268550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082F01AtanArgument = N3.frac (19589979097008654019549) (1061259268550000000000) := rfl
  have hInt10 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19589979097008654019549 : Int) * 1061259268550000000000 = (19589979097008654019549 : Int) * 1061259268550000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082F01U / q11EdgeS003G000082Y) = q11EdgeS003G000082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082F01LogK : Int := 4
def q11EdgeS003G000082F01LogDown : Rat := ((1040041079601 : Rat) / 1099511627776)
def q11EdgeS003G000082F01LogUp : Rat := ((520020539801 : Rat) / 549755813888)
def q11EdgeS003G000082F01LogY : Rat := ((-59470548175 : Rat) / 2139552707377)
theorem q11EdgeS003G000082F01LogK_exact : logRed q11EdgeS003G000082F01LogArgument = q11EdgeS003G000082F01LogK := by
  have hBridge1 : q11EdgeS003G000082F01LogArgument = N3.frac (384893552256319280552242453626560354474163401) (25431383460590469848806464288075360025000000) := rfl
  have hInt2 : (25431383460590469848806464288075360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8666017166172230967508144625037910146396601 : Int) * 384893552256319280552242453626560354474163401 + (-131156613487862035500883827394923144170269369 : Int) * 25431383460590469848806464288075360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082F01LogArgument.num = (384893552256319280552242453626560354474163401 : Int) ∧ q11EdgeS003G000082F01LogArgument.den = (25431383460590469848806464288075360025000000 : Nat) := N3.canonical hInt2 (8666017166172230967508144625037910146396601) (-131156613487862035500883827394923144170269369) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 384893552256319280552242453626560354474163401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (384893552256319280552242453626560354474163401 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 384893552256319280552242453626560354474163401 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (384893552256319280552242453626560354474163401 : Int) * 1 * (406902135369447517580903428609205760400000000 : Int) = (384893552256319280552242453626560354474163401 : Int) * 25431383460590469848806464288075360025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082F01LogArgument / pow2z (4 : Int)) = N3.frac (384893552256319280552242453626560354474163401) (406902135369447517580903428609205760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (406902135369447517580903428609205760400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406902135369447517580903428609205760399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (384893552256319280552242453626560354474163401 : Int) * 3 ≤ (4 : Int) * 406902135369447517580903428609205760400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 472927884708832228666886353557141978177509797 rfl
  have hBridge42 : (q11EdgeS003G000082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (406902135369447517580903428609205760400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406902135369447517580903428609205760399999999 rfl
  have hInt45 : (2 : Int) * 406902135369447517580903428609205760400000000 ≤ (384893552256319280552242453626560354474163401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340876386030062806494920503661269542622490203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G000082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G000082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 384893552256319280552242453626560354474163401 : Int) - (Nat.log2 25431383460590469848806464288075360025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G000082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G000082F01LogDown_exact : rdn (q11EdgeS003G000082F01LogArgument / pow2z q11EdgeS003G000082F01LogK) = q11EdgeS003G000082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G000082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G000082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F01LogArgument = N3.frac (384893552256319280552242453626560354474163401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (406902135369447517580903428609205760400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384893552256319280552242453626560354474163401 : Int) * 1 * (406902135369447517580903428609205760400000000 : Int) = (384893552256319280552242453626560354474163401 : Int) * 25431383460590469848806464288075360025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F01LogArgument / pow2z q11EdgeS003G000082F01LogK) = N3.frac (384893552256319280552242453626560354474163401) (406902135369447517580903428609205760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (406902135369447517580903428609205760400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1040041079601 : Int) * 406902135369447517580903428609205760400000000 ≤ (384893552256319280552242453626560354474163401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240086566617090642310780802230831968914226176 rfl
  have hInt18 : (384893552256319280552242453626560354474163401 : Int) * 1099511627776 < ((1040041079601 : Int)+1) * 406902135369447517580903428609205760400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166815568752356875270122626378373791485773823 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082F01LogArgument / pow2z q11EdgeS003G000082F01LogK)) = N3.frac (1040041079601) 1099511627776 := root129_rdn_cert (1040041079601 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082F01LogDown = N3.frac (1040041079601) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1040041079601 : Int) * 1099511627776 = (1040041079601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082F01LogArgument / pow2z q11EdgeS003G000082F01LogK)) = q11EdgeS003G000082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082F01LogUp_exact : rup (q11EdgeS003G000082F01LogArgument / pow2z q11EdgeS003G000082F01LogK) = q11EdgeS003G000082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G000082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G000082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F01LogArgument = N3.frac (384893552256319280552242453626560354474163401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (406902135369447517580903428609205760400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384893552256319280552242453626560354474163401 : Int) * 1 * (406902135369447517580903428609205760400000000 : Int) = (384893552256319280552242453626560354474163401 : Int) * 25431383460590469848806464288075360025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F01LogArgument / pow2z q11EdgeS003G000082F01LogK) = N3.frac (384893552256319280552242453626560354474163401) (406902135369447517580903428609205760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (406902135369447517580903428609205760400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1040041079602 : Int)-1) * 406902135369447517580903428609205760400000000 < (384893552256319280552242453626560354474163401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240086566617090642310780802230831968914226175 rfl
  have hInt18 : (384893552256319280552242453626560354474163401 : Int) * 1099511627776 ≤ (1040041079602 : Int) * 406902135369447517580903428609205760400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166815568752356875270122626378373791485773824 rfl
  have hBridge19 : (rup (q11EdgeS003G000082F01LogArgument / pow2z q11EdgeS003G000082F01LogK)) = N3.frac (1040041079602) 1099511627776 := root129_rup_cert (1040041079602 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082F01LogUp = N3.frac (520020539801) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1040041079602 : Int) * 549755813888 = (520020539801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082F01LogArgument / pow2z q11EdgeS003G000082F01LogK)) = q11EdgeS003G000082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082F01LogY_exact : logCoordinate q11EdgeS003G000082F01LogDown = q11EdgeS003G000082F01LogY := by
  have hBridge1 : q11EdgeS003G000082F01LogDown = N3.frac (1040041079601) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1040041079601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-59470548175 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082F01LogDown - (1 : Rat)) = N3.frac (-59470548175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1040041079601 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2139552707377 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082F01LogDown + (1 : Rat)) = N3.frac (2139552707377) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-59470548175 : Int) * 1099511627776 * (2139552707377 : Int) = (-59470548175 : Int) * 1099511627776 * (2139552707377 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082F01LogDown - (1 : Rat)) / (q11EdgeS003G000082F01LogDown + (1 : Rat))) = N3.frac (-59470548175) (2139552707377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082F01LogDown = ((q11EdgeS003G000082F01LogDown - (1 : Rat)) / (q11EdgeS003G000082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082F01LogDown = N3.frac (-59470548175) (2139552707377) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt23 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-59470548175 : Int) * 2139552707377 = (-59470548175 : Int) * 2139552707377 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082F01LogDown = q11EdgeS003G000082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082F01LogH0 : Rat := ((1393397461968357064678343064911701451903214873232845088252240603825263445842513759596484358347070739479503022368826593448667132 : Rat) / 1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757)
def q11EdgeS003G000082F01LogH1 : Rat := ((101483931838698835232357623589574968473886262289022163282383183600195410909563660123167736278471581511 : Rat) / 304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533)
def q11EdgeS003G000082F01LogH2 : Rat := ((66513671467010631881131296183543437651851422511693293185900621003485184832352 : Rat) / 332384816752348150935493496003874376485647296162909803703933968117120791177385)
def q11EdgeS003G000082F01LogH3 : Rat := ((2075812936561245213861992045031636950035317461094959 : Rat) / 14521958569087312896386861138642937189376369006212213)
def q11EdgeS003G000082F01LogH4 : Rat := ((50386374378988871454897044 : Rat) / 453190892976780808431792771)
def q11EdgeS003G000082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082F01LogP1 : Rat := ((3536746100234995830625 : Rat) / 4577685787644250590220129)
def q11EdgeS003G000082F01LogP2 : Rat := ((12508572977527451175013681665411133687890625 : Rat) / 20955207170400162909649150272212030576300676776641)
def q11EdgeS003G000082F01LogP3 : Rat := ((44239646697775063082957548924395804335928407888421276926025390625 : Rat) / 95926354041081717441700864647582792636550446223061992410947754146355206689)
def q11EdgeS003G000082F01LogP4 : Rat := ((156464397934129965558204276912507438332560353844769659067413649085099795849761962890625 : Rat) / 439120707554390402247056002291588863789544760247771747383759570749305573909076435674443221803242881)
def q11EdgeS003G000082F01LogP5 : Rat := ((553374849219150693736884704666683579580155530397560082439700418832840204419657106018495435490512847900390625 : Rat) / 2010156622032020248835357800254489331512517676448836339036954814610216872656683698514203482304581627139451948969875842151649)
def q11EdgeS003G000082F01LogP6 : Rat := ((1957146339943960043725459855311289156387159831074489008716751009521675021304208709913692377045372923287463902444899082183837890625 : Rat) / 9201865399614954742168850516539973456838918759253968329392692242439413788539928563865418068743790162262617025112827113173331947520499536979910342721)
theorem q11EdgeS003G000082F01LogH6_exact : hsum (q11EdgeS003G000082F01LogY ^ 2) 6 0 = q11EdgeS003G000082F01LogH6 := by
  have hBridge1 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt2 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge6 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge8 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082F01LogH5_exact : hsum (q11EdgeS003G000082F01LogY ^ 2) 5 1 = q11EdgeS003G000082F01LogH5 := by
  have hBridge1 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt2 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge6 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge8 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3536746100234995830625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4577685787644250590220129 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH6)) = q11EdgeS003G000082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F01LogY ^ 2) 5 0 q11EdgeS003G000082F01LogH6 q11EdgeS003G000082F01LogH5 q11EdgeS003G000082F01LogH6_exact hBridge32
theorem q11EdgeS003G000082F01LogH4_exact : hsum (q11EdgeS003G000082F01LogY ^ 2) 4 2 = q11EdgeS003G000082F01LogH4 := by
  have hBridge1 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt2 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge6 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge8 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F01LogH4 = N3.frac (50386374378988871454897044) (453190892976780808431792771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50354543664086756492421419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3536746100234995830625 : Int) * (1 : Int) * (50354543664086756492421419 : Int) = (3536746100234995830625 : Int) * 4577685787644250590220129 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH5) = N3.frac (3536746100234995830625) (50354543664086756492421419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50354543664086756492421419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (453190892976780808431792771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50354543664086756492421419 + (3536746100234995830625 : Int) * 9) * (453190892976780808431792771 : Int) = (50386374378988871454897044 : Int) * 9 * 50354543664086756492421419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH5)) = N3.frac (50386374378988871454897044) (453190892976780808431792771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453190892976780808431792771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (453190892976780808431792771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50386374378988871454897044 : Int) * 453190892976780808431792771 = (50386374378988871454897044 : Int) * 453190892976780808431792771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH5)) = q11EdgeS003G000082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F01LogY ^ 2) 4 1 q11EdgeS003G000082F01LogH5 q11EdgeS003G000082F01LogH4 q11EdgeS003G000082F01LogH5_exact hBridge32
theorem q11EdgeS003G000082F01LogH3_exact : hsum (q11EdgeS003G000082F01LogY ^ 2) 3 3 = q11EdgeS003G000082F01LogH3 := by
  have hBridge1 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt2 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge6 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge8 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F01LogH3 = N3.frac (2075812936561245213861992045031636950035317461094959) (14521958569087312896386861138642937189376369006212213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F01LogH4 = N3.frac (50386374378988871454897044) (453190892976780808431792771) := rfl
  have hInt19 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (453190892976780808431792771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2074565509869616128055265876948991027053767000887459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3536746100234995830625 : Int) * (50386374378988871454897044 : Int) * (2074565509869616128055265876948991027053767000887459 : Int) = (178203813089869400960881154663703283078637172500 : Int) * 4577685787644250590220129 * 453190892976780808431792771 := rfl
  have hBridge23 : ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH4) = N3.frac (178203813089869400960881154663703283078637172500) (2074565509869616128055265876948991027053767000887459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2074565509869616128055265876948991027053767000887459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14521958569087312896386861138642937189376369006212213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2074565509869616128055265876948991027053767000887459 + (178203813089869400960881154663703283078637172500 : Int) * 7) * (14521958569087312896386861138642937189376369006212213 : Int) = (2075812936561245213861992045031636950035317461094959 : Int) * 7 * 2074565509869616128055265876948991027053767000887459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH4)) = N3.frac (2075812936561245213861992045031636950035317461094959) (14521958569087312896386861138642937189376369006212213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14521958569087312896386861138642937189376369006212213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14521958569087312896386861138642937189376369006212213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2075812936561245213861992045031636950035317461094959 : Int) * 14521958569087312896386861138642937189376369006212213 = (2075812936561245213861992045031636950035317461094959 : Int) * 14521958569087312896386861138642937189376369006212213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH4)) = q11EdgeS003G000082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F01LogY ^ 2) 3 2 q11EdgeS003G000082F01LogH4 q11EdgeS003G000082F01LogH3 q11EdgeS003G000082F01LogH4_exact hBridge32
theorem q11EdgeS003G000082F01LogH2_exact : hsum (q11EdgeS003G000082F01LogY ^ 2) 2 4 = q11EdgeS003G000082F01LogH2 := by
  have hBridge1 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt2 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge6 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge8 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F01LogH2 = N3.frac (66513671467010631881131296183543437651851422511693293185900621003485184832352) (332384816752348150935493496003874376485647296162909803703933968117120791177385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F01LogH3 = N3.frac (2075812936561245213861992045031636950035317461094959) (14521958569087312896386861138642937189376369006212213) := rfl
  have hInt19 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14521958569087312896386861138642937189376369006212213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66476963350469630187098699200774875297129459232581960740786793623424158235477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3536746100234995830625 : Int) * (2075812936561245213861992045031636950035317461094959 : Int) * (66476963350469630187098699200774875297129459232581960740786793623424158235477 : Int) = (7341623308200338806519396553712470944392655822266489022765476012205319375 : Int) * 4577685787644250590220129 * 14521958569087312896386861138642937189376369006212213 := rfl
  have hBridge23 : ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH3) = N3.frac (7341623308200338806519396553712470944392655822266489022765476012205319375) (66476963350469630187098699200774875297129459232581960740786793623424158235477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66476963350469630187098699200774875297129459232581960740786793623424158235477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332384816752348150935493496003874376485647296162909803703933968117120791177385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66476963350469630187098699200774875297129459232581960740786793623424158235477 + (7341623308200338806519396553712470944392655822266489022765476012205319375 : Int) * 5) * (332384816752348150935493496003874376485647296162909803703933968117120791177385 : Int) = (66513671467010631881131296183543437651851422511693293185900621003485184832352 : Int) * 5 * 66476963350469630187098699200774875297129459232581960740786793623424158235477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH3)) = N3.frac (66513671467010631881131296183543437651851422511693293185900621003485184832352) (332384816752348150935493496003874376485647296162909803703933968117120791177385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332384816752348150935493496003874376485647296162909803703933968117120791177385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332384816752348150935493496003874376485647296162909803703933968117120791177385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66513671467010631881131296183543437651851422511693293185900621003485184832352 : Int) * 332384816752348150935493496003874376485647296162909803703933968117120791177385 = (66513671467010631881131296183543437651851422511693293185900621003485184832352 : Int) * 332384816752348150935493496003874376485647296162909803703933968117120791177385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH3)) = q11EdgeS003G000082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F01LogY ^ 2) 2 3 q11EdgeS003G000082F01LogH3 q11EdgeS003G000082F01LogH2 q11EdgeS003G000082F01LogH3_exact hBridge32
theorem q11EdgeS003G000082F01LogH1_exact : hsum (q11EdgeS003G000082F01LogY ^ 2) 1 5 = q11EdgeS003G000082F01LogH1 := by
  have hBridge1 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt2 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge6 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge8 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F01LogH1 = N3.frac (101483931838698835232357623589574968473886262289022163282383183600195410909563660123167736278471581511) (304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F01LogH2 = N3.frac (66513671467010631881131296183543437651851422511693293185900621003485184832352) (332384816752348150935493496003874376485647296162909803703933968117120791177385) := rfl
  have hInt19 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332384816752348150935493496003874376485647296162909803703933968117120791177385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3536746100234995830625 : Int) * (66513671467010631881131296183543437651851422511693293185900621003485184832352 : Int) * (304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533 : Int) = (47048393634652313287687060217940938501422671786889636734722757105823336567003482371352041922476000 : Int) * 4577685787644250590220129 * 332384816752348150935493496003874376485647296162909803703933968117120791177385 := rfl
  have hBridge23 : ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH2) = N3.frac (47048393634652313287687060217940938501422671786889636734722757105823336567003482371352041922476000) (304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533 + (47048393634652313287687060217940938501422671786889636734722757105823336567003482371352041922476000 : Int) * 3) * (304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533 : Int) = (101483931838698835232357623589574968473886262289022163282383183600195410909563660123167736278471581511 : Int) * 3 * 304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH2)) = N3.frac (101483931838698835232357623589574968473886262289022163282383183600195410909563660123167736278471581511) (304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101483931838698835232357623589574968473886262289022163282383183600195410909563660123167736278471581511 : Int) * 304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533 = (101483931838698835232357623589574968473886262289022163282383183600195410909563660123167736278471581511 : Int) * 304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH2)) = q11EdgeS003G000082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F01LogY ^ 2) 1 4 q11EdgeS003G000082F01LogH2 q11EdgeS003G000082F01LogH1 q11EdgeS003G000082F01LogH2_exact hBridge32
theorem q11EdgeS003G000082F01LogH0_exact : hsum (q11EdgeS003G000082F01LogY ^ 2) 0 6 = q11EdgeS003G000082F01LogH0 := by
  have hBridge1 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt2 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge6 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge8 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F01LogH0 = N3.frac (1393397461968357064678343064911701451903214873232845088252240603825263445842513759596484358347070739479503022368826593448667132) (1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F01LogH1 = N3.frac (101483931838698835232357623589574968473886262289022163282383183600195410909563660123167736278471581511) (304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533) := rfl
  have hInt19 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3536746100234995830625 : Int) * (101483931838698835232357623589574968473886262289022163282383183600195410909563660123167736278471581511 : Int) * (1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757 : Int) = (358922900167032235440109335340345165040123453801505299630917300383153091431956526141345109995671871862821732702634837574375 : Int) * 4577685787644250590220129 * 304310650335192548757209809588071082606154518851705820936945382529268762718989969922389152709647316533 := rfl
  have hBridge23 : ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH1) = N3.frac (358922900167032235440109335340345165040123453801505299630917300383153091431956526141345109995671871862821732702634837574375) (1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757 + (358922900167032235440109335340345165040123453801505299630917300383153091431956526141345109995671871862821732702634837574375 : Int) * 1) * (1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757 : Int) = (1393397461968357064678343064911701451903214873232845088252240603825263445842513759596484358347070739479503022368826593448667132 : Int) * 1 * 1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH1)) = N3.frac (1393397461968357064678343064911701451903214873232845088252240603825263445842513759596484358347070739479503022368826593448667132) (1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1393397461968357064678343064911701451903214873232845088252240603825263445842513759596484358347070739479503022368826593448667132 : Int) * 1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757 = (1393397461968357064678343064911701451903214873232845088252240603825263445842513759596484358347070739479503022368826593448667132 : Int) * 1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082F01LogY ^ 2) * q11EdgeS003G000082F01LogH1)) = q11EdgeS003G000082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F01LogY ^ 2) 0 5 q11EdgeS003G000082F01LogH1 q11EdgeS003G000082F01LogH0 q11EdgeS003G000082F01LogH1_exact hBridge32
theorem q11EdgeS003G000082F01LogP0_exact : (q11EdgeS003G000082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082F01LogP0 := by
  have hBridge1 : q11EdgeS003G000082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082F01LogP1_exact : (q11EdgeS003G000082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082F01LogP1 := by
  have hBridge1 : q11EdgeS003G000082F01LogP1 = N3.frac (3536746100234995830625) (4577685787644250590220129) := rfl
  have hBridge2 : q11EdgeS003G000082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt4 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge8 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge10 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3536746100234995830625 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 1 * 4577685787644250590220129 := rfl
  have hBridge15 : (q11EdgeS003G000082F01LogP0 * (q11EdgeS003G000082F01LogY ^ 2)) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3536746100234995830625 : Int) * 4577685787644250590220129 = (3536746100234995830625 : Int) * 4577685787644250590220129 := rfl
  have hBridge19 : (q11EdgeS003G000082F01LogP0 * (q11EdgeS003G000082F01LogY ^ 2)) = q11EdgeS003G000082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F01LogY ^ 2) 0 q11EdgeS003G000082F01LogP0 q11EdgeS003G000082F01LogP1 q11EdgeS003G000082F01LogP0_exact hBridge19
theorem q11EdgeS003G000082F01LogP2_exact : (q11EdgeS003G000082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082F01LogP2 := by
  have hBridge1 : q11EdgeS003G000082F01LogP2 = N3.frac (12508572977527451175013681665411133687890625) (20955207170400162909649150272212030576300676776641) := rfl
  have hBridge2 : q11EdgeS003G000082F01LogP1 = N3.frac (3536746100234995830625) (4577685787644250590220129) := rfl
  have hBridge3 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt4 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge8 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge10 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge9.trans hBridge8
  have hInt11 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20955207170400162909649150272212030576300676776641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3536746100234995830625 : Int) * (3536746100234995830625 : Int) * (20955207170400162909649150272212030576300676776641 : Int) = (12508572977527451175013681665411133687890625 : Int) * 4577685787644250590220129 * 4577685787644250590220129 := rfl
  have hBridge15 : (q11EdgeS003G000082F01LogP1 * (q11EdgeS003G000082F01LogY ^ 2)) = N3.frac (12508572977527451175013681665411133687890625) (20955207170400162909649150272212030576300676776641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20955207170400162909649150272212030576300676776641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20955207170400162909649150272212030576300676776641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12508572977527451175013681665411133687890625 : Int) * 20955207170400162909649150272212030576300676776641 = (12508572977527451175013681665411133687890625 : Int) * 20955207170400162909649150272212030576300676776641 := rfl
  have hBridge19 : (q11EdgeS003G000082F01LogP1 * (q11EdgeS003G000082F01LogY ^ 2)) = q11EdgeS003G000082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F01LogY ^ 2) 1 q11EdgeS003G000082F01LogP1 q11EdgeS003G000082F01LogP2 q11EdgeS003G000082F01LogP1_exact hBridge19
theorem q11EdgeS003G000082F01LogP3_exact : (q11EdgeS003G000082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082F01LogP3 := by
  have hBridge1 : q11EdgeS003G000082F01LogP3 = N3.frac (44239646697775063082957548924395804335928407888421276926025390625) (95926354041081717441700864647582792636550446223061992410947754146355206689) := rfl
  have hBridge2 : q11EdgeS003G000082F01LogP2 = N3.frac (12508572977527451175013681665411133687890625) (20955207170400162909649150272212030576300676776641) := rfl
  have hBridge3 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt4 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge8 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge10 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge9.trans hBridge8
  have hInt11 : (20955207170400162909649150272212030576300676776641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95926354041081717441700864647582792636550446223061992410947754146355206689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12508572977527451175013681665411133687890625 : Int) * (3536746100234995830625 : Int) * (95926354041081717441700864647582792636550446223061992410947754146355206689 : Int) = (44239646697775063082957548924395804335928407888421276926025390625 : Int) * 20955207170400162909649150272212030576300676776641 * 4577685787644250590220129 := rfl
  have hBridge15 : (q11EdgeS003G000082F01LogP2 * (q11EdgeS003G000082F01LogY ^ 2)) = N3.frac (44239646697775063082957548924395804335928407888421276926025390625) (95926354041081717441700864647582792636550446223061992410947754146355206689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95926354041081717441700864647582792636550446223061992410947754146355206689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95926354041081717441700864647582792636550446223061992410947754146355206689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44239646697775063082957548924395804335928407888421276926025390625 : Int) * 95926354041081717441700864647582792636550446223061992410947754146355206689 = (44239646697775063082957548924395804335928407888421276926025390625 : Int) * 95926354041081717441700864647582792636550446223061992410947754146355206689 := rfl
  have hBridge19 : (q11EdgeS003G000082F01LogP2 * (q11EdgeS003G000082F01LogY ^ 2)) = q11EdgeS003G000082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F01LogY ^ 2) 2 q11EdgeS003G000082F01LogP2 q11EdgeS003G000082F01LogP3 q11EdgeS003G000082F01LogP2_exact hBridge19
theorem q11EdgeS003G000082F01LogP4_exact : (q11EdgeS003G000082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082F01LogP4 := by
  have hBridge1 : q11EdgeS003G000082F01LogP4 = N3.frac (156464397934129965558204276912507438332560353844769659067413649085099795849761962890625) (439120707554390402247056002291588863789544760247771747383759570749305573909076435674443221803242881) := rfl
  have hBridge2 : q11EdgeS003G000082F01LogP3 = N3.frac (44239646697775063082957548924395804335928407888421276926025390625) (95926354041081717441700864647582792636550446223061992410947754146355206689) := rfl
  have hBridge3 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt4 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge8 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge10 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge9.trans hBridge8
  have hInt11 : (95926354041081717441700864647582792636550446223061992410947754146355206689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (439120707554390402247056002291588863789544760247771747383759570749305573909076435674443221803242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44239646697775063082957548924395804335928407888421276926025390625 : Int) * (3536746100234995830625 : Int) * (439120707554390402247056002291588863789544760247771747383759570749305573909076435674443221803242881 : Int) = (156464397934129965558204276912507438332560353844769659067413649085099795849761962890625 : Int) * 95926354041081717441700864647582792636550446223061992410947754146355206689 * 4577685787644250590220129 := rfl
  have hBridge15 : (q11EdgeS003G000082F01LogP3 * (q11EdgeS003G000082F01LogY ^ 2)) = N3.frac (156464397934129965558204276912507438332560353844769659067413649085099795849761962890625) (439120707554390402247056002291588863789544760247771747383759570749305573909076435674443221803242881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (439120707554390402247056002291588863789544760247771747383759570749305573909076435674443221803242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (439120707554390402247056002291588863789544760247771747383759570749305573909076435674443221803242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156464397934129965558204276912507438332560353844769659067413649085099795849761962890625 : Int) * 439120707554390402247056002291588863789544760247771747383759570749305573909076435674443221803242881 = (156464397934129965558204276912507438332560353844769659067413649085099795849761962890625 : Int) * 439120707554390402247056002291588863789544760247771747383759570749305573909076435674443221803242881 := rfl
  have hBridge19 : (q11EdgeS003G000082F01LogP3 * (q11EdgeS003G000082F01LogY ^ 2)) = q11EdgeS003G000082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F01LogY ^ 2) 3 q11EdgeS003G000082F01LogP3 q11EdgeS003G000082F01LogP4 q11EdgeS003G000082F01LogP3_exact hBridge19
theorem q11EdgeS003G000082F01LogP5_exact : (q11EdgeS003G000082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082F01LogP5 := by
  have hBridge1 : q11EdgeS003G000082F01LogP5 = N3.frac (553374849219150693736884704666683579580155530397560082439700418832840204419657106018495435490512847900390625) (2010156622032020248835357800254489331512517676448836339036954814610216872656683698514203482304581627139451948969875842151649) := rfl
  have hBridge2 : q11EdgeS003G000082F01LogP4 = N3.frac (156464397934129965558204276912507438332560353844769659067413649085099795849761962890625) (439120707554390402247056002291588863789544760247771747383759570749305573909076435674443221803242881) := rfl
  have hBridge3 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt4 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge8 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge10 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge9.trans hBridge8
  have hInt11 : (439120707554390402247056002291588863789544760247771747383759570749305573909076435674443221803242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2010156622032020248835357800254489331512517676448836339036954814610216872656683698514203482304581627139451948969875842151649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156464397934129965558204276912507438332560353844769659067413649085099795849761962890625 : Int) * (3536746100234995830625 : Int) * (2010156622032020248835357800254489331512517676448836339036954814610216872656683698514203482304581627139451948969875842151649 : Int) = (553374849219150693736884704666683579580155530397560082439700418832840204419657106018495435490512847900390625 : Int) * 439120707554390402247056002291588863789544760247771747383759570749305573909076435674443221803242881 * 4577685787644250590220129 := rfl
  have hBridge15 : (q11EdgeS003G000082F01LogP4 * (q11EdgeS003G000082F01LogY ^ 2)) = N3.frac (553374849219150693736884704666683579580155530397560082439700418832840204419657106018495435490512847900390625) (2010156622032020248835357800254489331512517676448836339036954814610216872656683698514203482304581627139451948969875842151649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2010156622032020248835357800254489331512517676448836339036954814610216872656683698514203482304581627139451948969875842151649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2010156622032020248835357800254489331512517676448836339036954814610216872656683698514203482304581627139451948969875842151649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (553374849219150693736884704666683579580155530397560082439700418832840204419657106018495435490512847900390625 : Int) * 2010156622032020248835357800254489331512517676448836339036954814610216872656683698514203482304581627139451948969875842151649 = (553374849219150693736884704666683579580155530397560082439700418832840204419657106018495435490512847900390625 : Int) * 2010156622032020248835357800254489331512517676448836339036954814610216872656683698514203482304581627139451948969875842151649 := rfl
  have hBridge19 : (q11EdgeS003G000082F01LogP4 * (q11EdgeS003G000082F01LogY ^ 2)) = q11EdgeS003G000082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F01LogY ^ 2) 4 q11EdgeS003G000082F01LogP4 q11EdgeS003G000082F01LogP5 q11EdgeS003G000082F01LogP4_exact hBridge19
theorem q11EdgeS003G000082F01LogP6_exact : (q11EdgeS003G000082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082F01LogP6 := by
  have hBridge1 : q11EdgeS003G000082F01LogP6 = N3.frac (1957146339943960043725459855311289156387159831074489008716751009521675021304208709913692377045372923287463902444899082183837890625) (9201865399614954742168850516539973456838918759253968329392692242439413788539928563865418068743790162262617025112827113173331947520499536979910342721) := rfl
  have hBridge2 : q11EdgeS003G000082F01LogP5 = N3.frac (553374849219150693736884704666683579580155530397560082439700418832840204419657106018495435490512847900390625) (2010156622032020248835357800254489331512517676448836339036954814610216872656683698514203482304581627139451948969875842151649) := rfl
  have hBridge3 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hInt4 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge8 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge10 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge9.trans hBridge8
  have hInt11 : (2010156622032020248835357800254489331512517676448836339036954814610216872656683698514203482304581627139451948969875842151649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9201865399614954742168850516539973456838918759253968329392692242439413788539928563865418068743790162262617025112827113173331947520499536979910342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (553374849219150693736884704666683579580155530397560082439700418832840204419657106018495435490512847900390625 : Int) * (3536746100234995830625 : Int) * (9201865399614954742168850516539973456838918759253968329392692242439413788539928563865418068743790162262617025112827113173331947520499536979910342721 : Int) = (1957146339943960043725459855311289156387159831074489008716751009521675021304208709913692377045372923287463902444899082183837890625 : Int) * 2010156622032020248835357800254489331512517676448836339036954814610216872656683698514203482304581627139451948969875842151649 * 4577685787644250590220129 := rfl
  have hBridge15 : (q11EdgeS003G000082F01LogP5 * (q11EdgeS003G000082F01LogY ^ 2)) = N3.frac (1957146339943960043725459855311289156387159831074489008716751009521675021304208709913692377045372923287463902444899082183837890625) (9201865399614954742168850516539973456838918759253968329392692242439413788539928563865418068743790162262617025112827113173331947520499536979910342721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9201865399614954742168850516539973456838918759253968329392692242439413788539928563865418068743790162262617025112827113173331947520499536979910342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9201865399614954742168850516539973456838918759253968329392692242439413788539928563865418068743790162262617025112827113173331947520499536979910342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1957146339943960043725459855311289156387159831074489008716751009521675021304208709913692377045372923287463902444899082183837890625 : Int) * 9201865399614954742168850516539973456838918759253968329392692242439413788539928563865418068743790162262617025112827113173331947520499536979910342721 = (1957146339943960043725459855311289156387159831074489008716751009521675021304208709913692377045372923287463902444899082183837890625 : Int) * 9201865399614954742168850516539973456838918759253968329392692242439413788539928563865418068743790162262617025112827113173331947520499536979910342721 := rfl
  have hBridge19 : (q11EdgeS003G000082F01LogP5 * (q11EdgeS003G000082F01LogY ^ 2)) = q11EdgeS003G000082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F01LogY ^ 2) 5 q11EdgeS003G000082F01LogP5 q11EdgeS003G000082F01LogP6 q11EdgeS003G000082F01LogP5_exact hBridge19
def q11EdgeS003G000082F01LogPositive : QI := ⟨((2987354211589 : Rat) / 1099511627776), ((2987354211591 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082F01LogPositive_exact : logPos q11EdgeS003G000082F01LogArgument q11EdgeS003G000082F01LogK = q11EdgeS003G000082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082F01LogArgument q11EdgeS003G000082F01LogK q11EdgeS003G000082F01LogDown q11EdgeS003G000082F01LogUp q11EdgeS003G000082F01LogY q11EdgeS003G000082F01LogH0 q11EdgeS003G000082F01LogP6 q11EdgeS003G000082F01LogPositive
    q11EdgeS003G000082F01LogDown_exact q11EdgeS003G000082F01LogUp_exact q11EdgeS003G000082F01LogY_exact q11EdgeS003G000082F01LogH0_exact q11EdgeS003G000082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F01LogDown = N3.frac (1040041079601) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082F01LogUp = N3.frac (520020539801) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G000082F01LogY = N3.frac (-59470548175) (2139552707377) := rfl
  have hBridge7 : q11EdgeS003G000082F01LogH0 = N3.frac (1393397461968357064678343064911701451903214873232845088252240603825263445842513759596484358347070739479503022368826593448667132) (1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757) := rfl
  have hBridge8 : q11EdgeS003G000082F01LogP6 = N3.frac (1957146339943960043725459855311289156387159831074489008716751009521675021304208709913692377045372923287463902444899082183837890625) (9201865399614954742168850516539973456838918759253968329392692242439413788539928563865418068743790162262617025112827113173331947520499536979910342721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1040041079601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1040041079600 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2139552707377 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139552707376 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-59470548175 : Int) * 1 < (0 : Int) * 2139552707377 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59470548174 rfl
  have hBridge16 : q11EdgeS003G000082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G000082F01LogY) = N3.frac (59470548175) (2139552707377) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-59470548175) (2139552707377))
  have hInt18 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-59470548175 : Int) * (1393397461968357064678343064911701451903214873232845088252240603825263445842513759596484358347070739479503022368826593448667132 : Int) * (2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389 : Int) = (-82866110888911909140554992121008493316627585555970431813217001381481419038043718003183091593713433782348658916843404543910098063145084100 : Int) * 2139552707377 * 1393038539068190032442902955576361106738174749779043582952609686524880292751081803070343013237075067607640200636123958611092757 := rfl
  have hBridge22 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogH0) = N3.frac (-82866110888911909140554992121008493316627585555970431813217001381481419038043718003183091593713433782348658916843404543910098063145084100) (2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-82866110888911909140554992121008493316627585555970431813217001381481419038043718003183091593713433782348658916843404543910098063145084100 : Int) * (2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389 : Int) = (-165732221777823818281109984242016986633255171111940863626434002762962838076087436006366183187426867564697317833686809087820196126290168200 : Int) * 1 * 2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogH0)) = N3.frac (-165732221777823818281109984242016986633255171111940863626434002762962838076087436006366183187426867564697317833686809087820196126290168200) (2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9201865399614954742168850516539973456838918759253968329392692242439413788539928563865418068743790162262617025112827113173331947520499536979910342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19687876028664916431944689111539105128023426287543181611883148413510193030163388734684430681244750943025360392157442848880533550193412866552842103827439494952817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59470548175 : Int) * (1957146339943960043725459855311289156387159831074489008716751009521675021304208709913692377045372923287463902444899082183837890625 : Int) * (19687876028664916431944689111539105128023426287543181611883148413510193030163388734684430681244750943025360392157442848880533550193412866552842103827439494952817 : Int) = (116392565695162202580650066799318551396277697685340260606397535841238658061166095413176842601207114595207701383922871150027215480804443359375 : Int) * 2139552707377 * 9201865399614954742168850516539973456838918759253968329392692242439413788539928563865418068743790162262617025112827113173331947520499536979910342721 := rfl
  have hBridge32 : ((-q11EdgeS003G000082F01LogY) * q11EdgeS003G000082F01LogP6) = N3.frac (116392565695162202580650066799318551396277697685340260606397535841238658061166095413176842601207114595207701383922871150027215480804443359375) (19687876028664916431944689111539105128023426287543181611883148413510193030163388734684430681244750943025360392157442848880533550193412866552842103827439494952817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2139552707377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-59470548175 : Int) * (-59470548175 : Int) * (4577685787644250590220129 : Int) = (3536746100234995830625 : Int) * 2139552707377 * 2139552707377 := rfl
  have hBridge37 : (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) = N3.frac (3536746100234995830625) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G000082F01LogY ^ 2) = (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogY) := pow_two q11EdgeS003G000082F01LogY
  have hBridge39 : (q11EdgeS003G000082F01LogY ^ 2) = N3.frac (3536746100234995830625) (4577685787644250590220129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4577685787644250590220129 - (3536746100234995830625 : Int) * 1) * (4577685787644250590220129 : Int) = (4574149041544015594389504 : Int) * 1 * 4577685787644250590220129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G000082F01LogY ^ 2)) = N3.frac (4574149041544015594389504) (4577685787644250590220129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19687876028664916431944689111539105128023426287543181611883148413510193030163388734684430681244750943025360392157442848880533550193412866552842103827439494952817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4577685787644250590220129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19672665063562367547251444103333139898551252576749664742130238400037459331605804541173933350951646200401752980232276844417197320730511880435392714619848797192192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4574149041544015594389504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (116392565695162202580650066799318551396277697685340260606397535841238658061166095413176842601207114595207701383922871150027215480804443359375 : Int) * 4577685787644250590220129 * (19672665063562367547251444103333139898551252576749664742130238400037459331605804541173933350951646200401752980232276844417197320730511880435392714619848797192192 : Int) = (116392565695162202580650066799318551396277697685340260606397535841238658061166095413176842601207114595207701383922871150027215480804443359375 : Int) * 19687876028664916431944689111539105128023426287543181611883148413510193030163388734684430681244750943025360392157442848880533550193412866552842103827439494952817 * (4574149041544015594389504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G000082F01LogY) * q11EdgeS003G000082F01LogP6) / ((1 : Rat) - (q11EdgeS003G000082F01LogY ^ 2))) = N3.frac (116392565695162202580650066799318551396277697685340260606397535841238658061166095413176842601207114595207701383922871150027215480804443359375) (19672665063562367547251444103333139898551252576749664742130238400037459331605804541173933350951646200401752980232276844417197320730511880435392714619848797192192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19672665063562367547251444103333139898551252576749664742130238400037459331605804541173933350951646200401752980232276844417197320730511880435392714619848797192192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9836332531781183773625722051666569949275626288374832371065119200018729665802902270586966675475823100200876490116138422208598660365255940217696357309924398596096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (116392565695162202580650066799318551396277697685340260606397535841238658061166095413176842601207114595207701383922871150027215480804443359375 : Int) * (9836332531781183773625722051666569949275626288374832371065119200018729665802902270586966675475823100200876490116138422208598660365255940217696357309924398596096 : Int) = (116392565695162202580650066799318551396277697685340260606397535841238658061166095413176842601207114595207701383922871150027215480804443359375 : Int) * 1 * 19672665063562367547251444103333139898551252576749664742130238400037459331605804541173933350951646200401752980232276844417197320730511880435392714619848797192192 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G000082F01LogY) * q11EdgeS003G000082F01LogP6) / ((1 : Rat) - (q11EdgeS003G000082F01LogY ^ 2)))) = N3.frac (116392565695162202580650066799318551396277697685340260606397535841238658061166095413176842601207114595207701383922871150027215480804443359375) (9836332531781183773625722051666569949275626288374832371065119200018729665802902270586966675475823100200876490116138422208598660365255940217696357309924398596096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G000082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G000082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G000082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G000082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((520020539801 : Int) * 1099511627776 - (1040041079601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G000082F01LogUp - q11EdgeS003G000082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1040041079601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1040041079601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1040041079601 : Int) = (1 : Int) * 1099511627776 * (1040041079601 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G000082F01LogUp - q11EdgeS003G000082F01LogDown) / q11EdgeS003G000082F01LogDown) = N3.frac (1) (1040041079601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9836332531781183773625722051666569949275626288374832371065119200018729665802902270586966675475823100200876490116138422208598660365255940217696357309924398596096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-165732221777823818281109984242016986633255171111940863626434002762962838076087436006366183187426867564697317833686809087820196126290168200 : Int) * 9836332531781183773625722051666569949275626288374832371065119200018729665802902270586966675475823100200876490116138422208598660365255940217696357309924398596096 - (116392565695162202580650066799318551396277697685340260606397535841238658061166095413176842601207114595207701383922871150027215480804443359375 : Int) * 2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389) * (2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176 : Int) = (-126347313899665507793128920455089586610585321046235612278073222761212053260947005747449854628550630895633640029251239254630082625164439370246496566342065828444425 : Int) * 2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389 * 9836332531781183773625722051666569949275626288374832371065119200018729665802902270586966675475823100200876490116138422208598660365255940217696357309924398596096 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082F01LogY) * q11EdgeS003G000082F01LogP6) / ((1 : Rat) - (q11EdgeS003G000082F01LogY ^ 2))))) = N3.frac (-126347313899665507793128920455089586610585321046235612278073222761212053260947005747449854628550630895633640029251239254630082625164439370246496566342065828444425) (2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G000082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1083465964718558050016184708564270810262045704180997027261754291155017162704692089321894312875230377267075762375272739186375756523310719580787591237350719488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-126347313899665507793128920455089586610585321046235612278073222761212053260947005747449854628550630895633640029251239254630082625164439370246496566342065828444425 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176) * (1083465964718558050016184708564270810262045704180997027261754291155017162704692089321894312875230377267075762375272739186375756523310719580787591237350719488000000000000000000000 : Int) = (2943758420602804067545983108327447180454960088784859399560985609073216228479862542929760084151213782137207321781544345106562938558033647348657336447004932011600254104876003445859 : Int) * 2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082F01LogY) * q11EdgeS003G000082F01LogP6) / ((1 : Rat) - (q11EdgeS003G000082F01LogY ^ 2))))) + ((q11EdgeS003G000082F01LogK : Rat) * L2.lo)) = N3.frac (2943758420602804067545983108327447180454960088784859399560985609073216228479862542929760084151213782137207321781544345106562938558033647348657336447004932011600254104876003445859) (1083465964718558050016184708564270810262045704180997027261754291155017162704692089321894312875230377267075762375272739186375756523310719580787591237350719488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9836332531781183773625722051666569949275626288374832371065119200018729665802902270586966675475823100200876490116138422208598660365255940217696357309924398596096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-165732221777823818281109984242016986633255171111940863626434002762962838076087436006366183187426867564697317833686809087820196126290168200 : Int) * 9836332531781183773625722051666569949275626288374832371065119200018729665802902270586966675475823100200876490116138422208598660365255940217696357309924398596096 + (116392565695162202580650066799318551396277697685340260606397535841238658061166095413176842601207114595207701383922871150027215480804443359375 : Int) * 2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389) * (2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176 : Int) = (-126347313899665507739355555103924649018324990184950441532992926430584852860791344188797594604291894814745938747493552311644124585792072898933923014210412996413175 : Int) * 2980479377743846770732338483772678565383465863369092230443934538291862905026409419304751145147440109652511905641122493273738200863825168389 * 9836332531781183773625722051666569949275626288374832371065119200018729665802902270586966675475823100200876490116138422208598660365255940217696357309924398596096 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F01LogY) * q11EdgeS003G000082F01LogP6) / ((1 : Rat) - (q11EdgeS003G000082F01LogY ^ 2))))) = N3.frac (-126347313899665507739355555103924649018324990184950441532992926430584852860791344188797594604291894814745938747493552311644124585792072898933923014210412996413175) (2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1040041079601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-126347313899665507739355555103924649018324990184950441532992926430584852860791344188797594604291894814745938747493552311644124585792072898933923014210412996413175 : Int) * 1040041079601 + (1 : Int) * 2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176) * (2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176 : Int) = (-126347313897480793251238264071087425977061053137630175534946606557396262882589162065276914929032970914871497468504548781578331046149929232011084307404235203364599 : Int) * 2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176 * 1040041079601 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F01LogY) * q11EdgeS003G000082F01LogP6) / ((1 : Rat) - (q11EdgeS003G000082F01LogY ^ 2))))) + ((q11EdgeS003G000082F01LogUp - q11EdgeS003G000082F01LogDown) / q11EdgeS003G000082F01LogDown)) = N3.frac (-126347313897480793251238264071087425977061053137630175534946606557396262882589162065276914929032970914871497468504548781578331046149929232011084307404235203364599) (2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G000082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1083465964718558050016184708564270810262045704180997027261754291155017162704692089321894312875230377267075762375272739186375756523310719580787591237350719488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-126347313897480793251238264071087425977061053137630175534946606557396262882589162065276914929032970914871497468504548781578331046149929232011084307404235203364599 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176) * (1083465964718558050016184708564270810262045704180997027261754291155017162704692089321894312875230377267075762375272739186375756523310719580787591237350719488000000000000000000000 : Int) = (2943758420603845820623957154864545099175374457931371119920910542933172080744849541403399689630797303826996378449294871066358585919732666799968522961437518258968579068519253980061 : Int) * 2272192814841453451707541793934977658282669672614586277716042535204326552800470424505589302034915136146402469216827975530186290544374122190287858538592536075698176 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F01LogY) * q11EdgeS003G000082F01LogP6) / ((1 : Rat) - (q11EdgeS003G000082F01LogY ^ 2))))) + ((q11EdgeS003G000082F01LogUp - q11EdgeS003G000082F01LogDown) / q11EdgeS003G000082F01LogDown)) + ((q11EdgeS003G000082F01LogK : Rat) * L2.hi)) = N3.frac (2943758420603845820623957154864545099175374457931371119920910542933172080744849541403399689630797303826996378449294871066358585919732666799968522961437518258968579068519253980061) (1083465964718558050016184708564270810262045704180997027261754291155017162704692089321894312875230377267075762375272739186375756523310719580787591237350719488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1083465964718558050016184708564270810262045704180997027261754291155017162704692089321894312875230377267075762375272739186375756523310719580787591237350719488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2987354211589 : Int) * 1083465964718558050016184708564270810262045704180997027261754291155017162704692089321894312875230377267075762375272739186375756523310719580787591237350719488000000000000000000000 ≤ (2943758420602804067545983108327447180454960088784859399560985609073216228479862542929760084151213782137207321781544345106562938558033647348657336447004932011600254104876003445859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 972681674449042424496627675635024369047544943102536828568917866074023286218439482885069516418111948697239442284943295539131444764595392360621570818667759035440367397814176579584 rfl
  have hInt115 : (2943758420602804067545983108327447180454960088784859399560985609073216228479862542929760084151213782137207321781544345106562938558033647348657336447004932011600254104876003445859 : Int) * 1099511627776 < ((2987354211589 : Int)+1) * 1083465964718558050016184708564270810262045704180997027261754291155017162704692089321894312875230377267075762375272739186375756523310719580787591237350719488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110784290269515625519557032929246441214500761078460198692836425080993876486252606436824796457118428569836320090329443647244311758715327220166020418682960452559632602185823420415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082F01LogY) * q11EdgeS003G000082F01LogP6) / ((1 : Rat) - (q11EdgeS003G000082F01LogY ^ 2))))) + ((q11EdgeS003G000082F01LogK : Rat) * L2.lo))) = N3.frac (2987354211589) 1099511627776 := root129_rdn_cert (2987354211589 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1083465964718558050016184708564270810262045704180997027261754291155017162704692089321894312875230377267075762375272739186375756523310719580787591237350719488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2987354211591 : Int)-1) * 1083465964718558050016184708564270810262045704180997027261754291155017162704692089321894312875230377267075762375272739186375756523310719580787591237350719488000000000000000000000 < (2943758420603845820623957154864545099175374457931371119920910542933172080744849541403399689630797303826996378449294871066358585919732666799968522961437518258968579068519253980061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034635332234386534766551550455299620286752724124724426836361522292237306741657441602502271229449386260050882244727519334124402135533734781546601442775416545366781614036757774335 rfl
  have hInt119 : (2943758420603845820623957154864545099175374457931371119920910542933172080744849541403399689630797303826996378449294871066358585919732666799968522961437518258968579068519253980061 : Int) * 1099511627776 ≤ (2987354211591 : Int) * 1083465964718558050016184708564270810262045704180997027261754291155017162704692089321894312875230377267075762375272739186375756523310719580787591237350719488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48830632484171515249633158108971189975292980056272600425392768862779855963034647719392041645780991007024880130545219852251354387776984799240989794575302942633218385963242225664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F01LogY) * q11EdgeS003G000082F01LogP6) / ((1 : Rat) - (q11EdgeS003G000082F01LogY ^ 2))))) + ((q11EdgeS003G000082F01LogUp - q11EdgeS003G000082F01LogDown) / q11EdgeS003G000082F01LogDown)) + ((q11EdgeS003G000082F01LogK : Rat) * L2.hi))) = N3.frac (2987354211591) 1099511627776 := root129_rup_cert (2987354211591 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G000082F01LogPositive.lo = N3.frac (2987354211589) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G000082F01LogPositive.hi = N3.frac (2987354211591) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2987354211589 : Int) * 1099511627776 = (2987354211589 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082F01LogY) * q11EdgeS003G000082F01LogP6) / ((1 : Rat) - (q11EdgeS003G000082F01LogY ^ 2))))) + ((q11EdgeS003G000082F01LogK : Rat) * L2.lo))) = q11EdgeS003G000082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2987354211591 : Int) * 1099511627776 = (2987354211591 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G000082F01LogY * q11EdgeS003G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F01LogY) * q11EdgeS003G000082F01LogP6) / ((1 : Rat) - (q11EdgeS003G000082F01LogY ^ 2))))) + ((q11EdgeS003G000082F01LogUp - q11EdgeS003G000082F01LogDown) / q11EdgeS003G000082F01LogDown)) + ((q11EdgeS003G000082F01LogK : Rat) * L2.hi))) = q11EdgeS003G000082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G000082F01LogValue : QI := ⟨((2987354211589 : Rat) / 1099511627776), ((2987354211591 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082F01LogValue_exact : logI q11EdgeS003G000082F01LogArgument = q11EdgeS003G000082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082F01LogArgument q11EdgeS003G000082F01LogK q11EdgeS003G000082F01LogPositive q11EdgeS003G000082F01LogValue q11EdgeS003G000082F01LogK_exact q11EdgeS003G000082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F01LogArgument = N3.frac (384893552256319280552242453626560354474163401) (25431383460590469848806464288075360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt7 : (0 : Int) * 25431383460590469848806464288075360025000000 < (384893552256319280552242453626560354474163401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384893552256319280552242453626560354474163400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082F01LogPositive.lo = N3.frac (2987354211589) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G000082F01LogPositive.hi = N3.frac (2987354211591) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G000082F01LogValue.lo = N3.frac (2987354211589) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G000082F01LogValue.hi = N3.frac (2987354211591) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2987354211589 : Int) * 1099511627776 = (2987354211589 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G000082F01LogPositive.lo = q11EdgeS003G000082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2987354211591 : Int) * 1099511627776 = (2987354211591 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G000082F01LogPositive.hi = q11EdgeS003G000082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082F01AtanMagnitude : Rat := ((19589979097008654019549 : Rat) / 1061259268550000000000)
def q11EdgeS003G000082F01AtanReduced : Rat := ((1061259268550000000000 : Rat) / 19589979097008654019549)
def q11EdgeS003G000082F01AtanRatio : Rat := ((1061259268550000000000 : Rat) / 19589979097008654019549)
def q11EdgeS003G000082F01AtanDown : Rat := ((59564479373 : Rat) / 1099511627776)
def q11EdgeS003G000082F01AtanUp : Rat := ((29782239687 : Rat) / 549755813888)
def q11EdgeS003G000082F01AtanIndex : Nat := 0
theorem q11EdgeS003G000082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082F01AtanArgument = q11EdgeS003G000082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082F01AtanArgument = N3.frac (19589979097008654019549) (1061259268550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (0 : Int) * 1061259268550000000000 ≤ (19589979097008654019549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19589979097008654019549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082F01AtanMagnitude = N3.frac (19589979097008654019549) (1061259268550000000000) := rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19589979097008654019549 : Int) * 1061259268550000000000 = (19589979097008654019549 : Int) * 1061259268550000000000 := rfl
  have hBridge11 : q11EdgeS003G000082F01AtanArgument = q11EdgeS003G000082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082F01AtanMagnitude = q11EdgeS003G000082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G000082F01AtanMagnitude = N3.frac (19589979097008654019549) (1061259268550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (1 : Int) * 1061259268550000000000 < (19589979097008654019549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18528719828458654019548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19589979097008654019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19589979097008654019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1061259268550000000000 * (19589979097008654019549 : Int) = (1061259268550000000000 : Int) * 1 * (19589979097008654019549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082F01AtanMagnitude) = N3.frac (1061259268550000000000) (19589979097008654019549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082F01AtanReduced = N3.frac (1061259268550000000000) (19589979097008654019549) := rfl
  have hInt14 : (19589979097008654019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19589979097008654019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1061259268550000000000 : Int) * 19589979097008654019549 = (1061259268550000000000 : Int) * 19589979097008654019549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082F01AtanMagnitude) = q11EdgeS003G000082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082F01AtanIndex_exact : atIdx q11EdgeS003G000082F01AtanReduced = q11EdgeS003G000082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G000082F01AtanReduced = N3.frac (1061259268550000000000) (19589979097008654019549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19589979097008654019549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19589979097008654019548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1061259268550000000000 : Int) * 8 < (1 : Int) * 19589979097008654019549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11099904948608654019548 rfl
  have hBridge13 : q11EdgeS003G000082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G000082F01AtanIndex]
theorem q11EdgeS003G000082F01AtanRatio_exact : (q11EdgeS003G000082F01AtanReduced - (q11EdgeS003G000082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082F01AtanReduced * ((q11EdgeS003G000082F01AtanIndex : Rat) / 4)) = q11EdgeS003G000082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G000082F01AtanReduced = N3.frac (1061259268550000000000) (19589979097008654019549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G000082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G000082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G000082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19589979097008654019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19589979097008654019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1061259268550000000000 : Int) * 1 - (0 : Int) * 19589979097008654019549) * (19589979097008654019549 : Int) = (1061259268550000000000 : Int) * 19589979097008654019549 * 1 := rfl
  have hBridge16 : (q11EdgeS003G000082F01AtanReduced - ((q11EdgeS003G000082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1061259268550000000000) (19589979097008654019549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19589979097008654019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061259268550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19589979097008654019549 * 1 := rfl
  have hBridge22 : (q11EdgeS003G000082F01AtanReduced * ((q11EdgeS003G000082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082F01AtanReduced * ((q11EdgeS003G000082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19589979097008654019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19589979097008654019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1061259268550000000000 : Int) * 1 * (19589979097008654019549 : Int) = (1061259268550000000000 : Int) * 19589979097008654019549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082F01AtanReduced - ((q11EdgeS003G000082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082F01AtanReduced * ((q11EdgeS003G000082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1061259268550000000000) (19589979097008654019549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082F01AtanRatio = N3.frac (1061259268550000000000) (19589979097008654019549) := rfl
  have hInt35 : (19589979097008654019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19589979097008654019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1061259268550000000000 : Int) * 19589979097008654019549 = (1061259268550000000000 : Int) * 19589979097008654019549 := rfl
  have hBridge38 : ((q11EdgeS003G000082F01AtanReduced - ((q11EdgeS003G000082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082F01AtanReduced * ((q11EdgeS003G000082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082F01AtanDown_exact : rdn q11EdgeS003G000082F01AtanRatio = q11EdgeS003G000082F01AtanDown := by
  have hBridge1 : q11EdgeS003G000082F01AtanRatio = N3.frac (1061259268550000000000) (19589979097008654019549) := rfl
  have hInt2 : 0 < (19589979097008654019549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59564479373 : Int) * 19589979097008654019549 ≤ (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14504484894880050737223 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 < ((59564479373 : Int)+1) * 19589979097008654019549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5085494202128603282325 rfl
  have hBridge5 : (rdn q11EdgeS003G000082F01AtanRatio) = N3.frac (59564479373) 1099511627776 := root129_rdn_cert (59564479373 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59564479373 : Int) * 1099511627776 = (59564479373 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082F01AtanRatio) = q11EdgeS003G000082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082F01AtanUp_exact : rup q11EdgeS003G000082F01AtanRatio = q11EdgeS003G000082F01AtanUp := by
  have hBridge1 : q11EdgeS003G000082F01AtanRatio = N3.frac (1061259268550000000000) (19589979097008654019549) := rfl
  have hInt2 : 0 < (19589979097008654019549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59564479374 : Int)-1) * 19589979097008654019549 < (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14504484894880050737222 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 ≤ (59564479374 : Int) * 19589979097008654019549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5085494202128603282326 rfl
  have hBridge5 : (rup q11EdgeS003G000082F01AtanRatio) = N3.frac (59564479374) 1099511627776 := root129_rup_cert (59564479374 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082F01AtanUp = N3.frac (29782239687) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59564479374 : Int) * 549755813888 = (29782239687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082F01AtanRatio) = q11EdgeS003G000082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082F01AtanH0 : Rat := ((1276965463002596322575183833172265100945724986293556348611934283645619789454322144238124118835998187562951613242980373700779 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G000082F01AtanH1 : Rat := ((351818563068663418090164447371746592035251735664814268008729662693088355268445171046542970653012429 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G000082F01AtanH2 : Rat := ((174552019491038036301482842659591057407990269401381025992486244955130152059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G000082F01AtanH3 : Rat := ((144359188204630016955125145618824568709002429402799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G000082F01AtanH4 : Rat := ((13266252670934132039509775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G000082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082F01AtanP1 : Rat := ((3547927202976542473129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G000082F01AtanP2 : Rat := ((12587787437620952013599101511940903687050641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G000082F01AtanP3 : Rat := ((44660553475221762889741448472401959038552157566884109614004725689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G000082F01AtanP4 : Rat := ((158452392574727852880910827736187604585587094709830545886900986061542592576229298510881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G000082F01AtanP5 : Rat := ((562177553992595258301369525658000809316035522213081653179009097837272217936894747527294187510166528656616649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G000082F01AtanP6 : Rat := ((1994565036713142682417186155630595984504155175433432509380513926534182860848782131062307556128682401871447410998155370424136524721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G000082F01AtanH6_exact : hsum (-q11EdgeS003G000082F01AtanDown ^ 2) 6 0 = q11EdgeS003G000082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59564479373 : Int) * (59564479373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01AtanDown ^ 2) = (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) := pow_two q11EdgeS003G000082F01AtanDown
  have hBridge8 : (q11EdgeS003G000082F01AtanDown ^ 2) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F01AtanDown ^ 2)) = N3.frac (-3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082F01AtanH5_exact : hsum (-q11EdgeS003G000082F01AtanDown ^ 2) 5 1 = q11EdgeS003G000082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59564479373 : Int) * (59564479373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01AtanDown ^ 2) = (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) := pow_two q11EdgeS003G000082F01AtanDown
  have hBridge8 : (q11EdgeS003G000082F01AtanDown ^ 2) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F01AtanDown ^ 2)) = N3.frac (-3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3547927202976542473129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH6)) = q11EdgeS003G000082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F01AtanDown ^ 2) 5 0 q11EdgeS003G000082F01AtanH6 q11EdgeS003G000082F01AtanH5 q11EdgeS003G000082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2d31b5acde3f3a0a : q11EdgeS003G000082F01AtanH4 = N3.frac (13266252670934132039509775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanH4_exact : hsum (-q11EdgeS003G000082F01AtanDown ^ 2) 4 2 = q11EdgeS003G000082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59564479373 : Int) * (59564479373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01AtanDown ^ 2) = (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) := pow_two q11EdgeS003G000082F01AtanDown
  have hBridge8 : (q11EdgeS003G000082F01AtanDown ^ 2) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F01AtanDown ^ 2)) = N3.frac (-3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F01AtanH4 = N3.frac (13266252670934132039509775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2d31b5acde3f3a0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3547927202976542473129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3547927202976542473129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH5) = N3.frac (-3547927202976542473129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3547927202976542473129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13266252670934132039509775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH5)) = N3.frac (13266252670934132039509775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13266252670934132039509775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13266252670934132039509775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH5)) = q11EdgeS003G000082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F01AtanDown ^ 2) 4 1 q11EdgeS003G000082F01AtanH5 q11EdgeS003G000082F01AtanH4 q11EdgeS003G000082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6e20f2529ec65ec4 : q11EdgeS003G000082F01AtanH3 = N3.frac (144359188204630016955125145618824568709002429402799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanH3_exact : hsum (-q11EdgeS003G000082F01AtanDown ^ 2) 3 3 = q11EdgeS003G000082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59564479373 : Int) * (59564479373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01AtanDown ^ 2) = (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) := pow_two q11EdgeS003G000082F01AtanDown
  have hBridge8 : (q11EdgeS003G000082F01AtanDown ^ 2) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F01AtanDown ^ 2)) = N3.frac (-3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F01AtanH3 = N3.frac (144359188204630016955125145618824568709002429402799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e20f2529ec65ec4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F01AtanH4 = N3.frac (13266252670934132039509775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2d31b5acde3f3a0a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3547927202976542473129 : Int) * (13266252670934132039509775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-47067698732767421005664688583921462419270335975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH4) = N3.frac (-47067698732767421005664688583921462419270335975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-47067698732767421005664688583921462419270335975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144359188204630016955125145618824568709002429402799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH4)) = N3.frac (144359188204630016955125145618824568709002429402799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144359188204630016955125145618824568709002429402799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144359188204630016955125145618824568709002429402799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH4)) = q11EdgeS003G000082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F01AtanDown ^ 2) 3 2 q11EdgeS003G000082F01AtanH4 q11EdgeS003G000082F01AtanH3 q11EdgeS003G000082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f3b829b26f147cde : q11EdgeS003G000082F01AtanH2 = N3.frac (174552019491038036301482842659591057407990269401381025992486244955130152059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanH2_exact : hsum (-q11EdgeS003G000082F01AtanDown ^ 2) 2 4 = q11EdgeS003G000082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59564479373 : Int) * (59564479373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01AtanDown ^ 2) = (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) := pow_two q11EdgeS003G000082F01AtanDown
  have hBridge8 : (q11EdgeS003G000082F01AtanDown ^ 2) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F01AtanDown ^ 2)) = N3.frac (-3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F01AtanH2 = N3.frac (174552019491038036301482842659591057407990269401381025992486244955130152059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3b829b26f147cde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F01AtanH3 = N3.frac (144359188204630016955125145618824568709002429402799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e20f2529ec65ec4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3547927202976542473129 : Int) * (144359188204630016955125145618824568709002429402799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-73167984404402465452721982791575131786127277861050172310553794567841153 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH3) = N3.frac (-73167984404402465452721982791575131786127277861050172310553794567841153) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-73167984404402465452721982791575131786127277861050172310553794567841153 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174552019491038036301482842659591057407990269401381025992486244955130152059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH3)) = N3.frac (174552019491038036301482842659591057407990269401381025992486244955130152059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174552019491038036301482842659591057407990269401381025992486244955130152059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174552019491038036301482842659591057407990269401381025992486244955130152059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH3)) = q11EdgeS003G000082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F01AtanDown ^ 2) 2 3 q11EdgeS003G000082F01AtanH3 q11EdgeS003G000082F01AtanH2 q11EdgeS003G000082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f87d67af19c3a46e : q11EdgeS003G000082F01AtanH1 = N3.frac (351818563068663418090164447371746592035251735664814268008729662693088355268445171046542970653012429) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanH1_exact : hsum (-q11EdgeS003G000082F01AtanDown ^ 2) 1 5 = q11EdgeS003G000082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59564479373 : Int) * (59564479373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01AtanDown ^ 2) = (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) := pow_two q11EdgeS003G000082F01AtanDown
  have hBridge8 : (q11EdgeS003G000082F01AtanDown ^ 2) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F01AtanDown ^ 2)) = N3.frac (-3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F01AtanH1 = N3.frac (351818563068663418090164447371746592035251735664814268008729662693088355268445171046542970653012429) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f87d67af19c3a46e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F01AtanH2 = N3.frac (174552019491038036301482842659591057407990269401381025992486244955130152059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3b829b26f147cde
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3547927202976542473129 : Int) * (174552019491038036301482842659591057407990269401381025992486244955130152059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-619297858286745505014134146229506874194510524033439032532202597577899485360519707245773691522611 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH2) = N3.frac (-619297858286745505014134146229506874194510524033439032532202597577899485360519707245773691522611) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-619297858286745505014134146229506874194510524033439032532202597577899485360519707245773691522611 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351818563068663418090164447371746592035251735664814268008729662693088355268445171046542970653012429 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH2)) = N3.frac (351818563068663418090164447371746592035251735664814268008729662693088355268445171046542970653012429) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351818563068663418090164447371746592035251735664814268008729662693088355268445171046542970653012429 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351818563068663418090164447371746592035251735664814268008729662693088355268445171046542970653012429 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH2)) = q11EdgeS003G000082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F01AtanDown ^ 2) 1 4 q11EdgeS003G000082F01AtanH2 q11EdgeS003G000082F01AtanH1 q11EdgeS003G000082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2ebee72f41abaa0e : q11EdgeS003G000082F01AtanH0 = N3.frac (1276965463002596322575183833172265100945724986293556348611934283645619789454322144238124118835998187562951613242980373700779) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanH0_exact : hsum (-q11EdgeS003G000082F01AtanDown ^ 2) 0 6 = q11EdgeS003G000082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59564479373 : Int) * (59564479373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F01AtanDown ^ 2) = (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) := pow_two q11EdgeS003G000082F01AtanDown
  have hBridge8 : (q11EdgeS003G000082F01AtanDown ^ 2) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F01AtanDown ^ 2)) = N3.frac (-3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F01AtanH0 = N3.frac (1276965463002596322575183833172265100945724986293556348611934283645619789454322144238124118835998187562951613242980373700779) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ebee72f41abaa0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F01AtanH1 = N3.frac (351818563068663418090164447371746592035251735664814268008729662693088355268445171046542970653012429) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f87d67af19c3a46e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3547927202976542473129 : Int) * (351818563068663418090164447371746592035251735664814268008729662693088355268445171046542970653012429 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1248226650423429304496156969225776847479381156909290239242097842000783444014247103550331037670038997820456883529635520341 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH1) = N3.frac (-1248226650423429304496156969225776847479381156909290239242097842000783444014247103550331037670038997820456883529635520341) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1248226650423429304496156969225776847479381156909290239242097842000783444014247103550331037670038997820456883529635520341 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276965463002596322575183833172265100945724986293556348611934283645619789454322144238124118835998187562951613242980373700779 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH1)) = N3.frac (1276965463002596322575183833172265100945724986293556348611934283645619789454322144238124118835998187562951613242980373700779) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276965463002596322575183833172265100945724986293556348611934283645619789454322144238124118835998187562951613242980373700779 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276965463002596322575183833172265100945724986293556348611934283645619789454322144238124118835998187562951613242980373700779 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082F01AtanDown ^ 2)) * q11EdgeS003G000082F01AtanH1)) = q11EdgeS003G000082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F01AtanDown ^ 2) 0 5 q11EdgeS003G000082F01AtanH1 q11EdgeS003G000082F01AtanH0 q11EdgeS003G000082F01AtanH1_exact hBridge33
theorem q11EdgeS003G000082F01AtanP0_exact : (q11EdgeS003G000082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G000082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_020276f2dc44e908 : q11EdgeS003G000082F01AtanP1 = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanP1_exact : (q11EdgeS003G000082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G000082F01AtanP1 = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_020276f2dc44e908
  have hBridge2 : q11EdgeS003G000082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59564479373 : Int) * (59564479373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F01AtanDown ^ 2) = (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) := pow_two q11EdgeS003G000082F01AtanDown
  have hBridge10 : (q11EdgeS003G000082F01AtanDown ^ 2) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3547927202976542473129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F01AtanP0 * (q11EdgeS003G000082F01AtanDown ^ 2)) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3547927202976542473129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3547927202976542473129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F01AtanP0 * (q11EdgeS003G000082F01AtanDown ^ 2)) = q11EdgeS003G000082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F01AtanDown ^ 2) 0 q11EdgeS003G000082F01AtanP0 q11EdgeS003G000082F01AtanP1 q11EdgeS003G000082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a53ffefae95f2568 : q11EdgeS003G000082F01AtanP2 = N3.frac (12587787437620952013599101511940903687050641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanP2_exact : (q11EdgeS003G000082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G000082F01AtanP2 = N3.frac (12587787437620952013599101511940903687050641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a53ffefae95f2568
  have hBridge2 : q11EdgeS003G000082F01AtanP1 = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_020276f2dc44e908
  have hBridge3 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59564479373 : Int) * (59564479373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F01AtanDown ^ 2) = (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) := pow_two q11EdgeS003G000082F01AtanDown
  have hBridge10 : (q11EdgeS003G000082F01AtanDown ^ 2) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3547927202976542473129 : Int) * (3547927202976542473129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12587787437620952013599101511940903687050641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F01AtanP1 * (q11EdgeS003G000082F01AtanDown ^ 2)) = N3.frac (12587787437620952013599101511940903687050641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12587787437620952013599101511940903687050641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12587787437620952013599101511940903687050641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F01AtanP1 * (q11EdgeS003G000082F01AtanDown ^ 2)) = q11EdgeS003G000082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F01AtanDown ^ 2) 1 q11EdgeS003G000082F01AtanP1 q11EdgeS003G000082F01AtanP2 q11EdgeS003G000082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b30cb7fef314649b : q11EdgeS003G000082F01AtanP3 = N3.frac (44660553475221762889741448472401959038552157566884109614004725689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanP3_exact : (q11EdgeS003G000082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G000082F01AtanP3 = N3.frac (44660553475221762889741448472401959038552157566884109614004725689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b30cb7fef314649b
  have hBridge2 : q11EdgeS003G000082F01AtanP2 = N3.frac (12587787437620952013599101511940903687050641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a53ffefae95f2568
  have hBridge3 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59564479373 : Int) * (59564479373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F01AtanDown ^ 2) = (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) := pow_two q11EdgeS003G000082F01AtanDown
  have hBridge10 : (q11EdgeS003G000082F01AtanDown ^ 2) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12587787437620952013599101511940903687050641 : Int) * (3547927202976542473129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (44660553475221762889741448472401959038552157566884109614004725689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F01AtanP2 * (q11EdgeS003G000082F01AtanDown ^ 2)) = N3.frac (44660553475221762889741448472401959038552157566884109614004725689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44660553475221762889741448472401959038552157566884109614004725689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (44660553475221762889741448472401959038552157566884109614004725689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F01AtanP2 * (q11EdgeS003G000082F01AtanDown ^ 2)) = q11EdgeS003G000082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F01AtanDown ^ 2) 2 q11EdgeS003G000082F01AtanP2 q11EdgeS003G000082F01AtanP3 q11EdgeS003G000082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e523eaeaa3bbc213 : q11EdgeS003G000082F01AtanP4 = N3.frac (158452392574727852880910827736187604585587094709830545886900986061542592576229298510881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanP4_exact : (q11EdgeS003G000082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G000082F01AtanP4 = N3.frac (158452392574727852880910827736187604585587094709830545886900986061542592576229298510881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e523eaeaa3bbc213
  have hBridge2 : q11EdgeS003G000082F01AtanP3 = N3.frac (44660553475221762889741448472401959038552157566884109614004725689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b30cb7fef314649b
  have hBridge3 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59564479373 : Int) * (59564479373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F01AtanDown ^ 2) = (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) := pow_two q11EdgeS003G000082F01AtanDown
  have hBridge10 : (q11EdgeS003G000082F01AtanDown ^ 2) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44660553475221762889741448472401959038552157566884109614004725689 : Int) * (3547927202976542473129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (158452392574727852880910827736187604585587094709830545886900986061542592576229298510881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F01AtanP3 * (q11EdgeS003G000082F01AtanDown ^ 2)) = N3.frac (158452392574727852880910827736187604585587094709830545886900986061542592576229298510881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158452392574727852880910827736187604585587094709830545886900986061542592576229298510881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (158452392574727852880910827736187604585587094709830545886900986061542592576229298510881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F01AtanP3 * (q11EdgeS003G000082F01AtanDown ^ 2)) = q11EdgeS003G000082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F01AtanDown ^ 2) 3 q11EdgeS003G000082F01AtanP3 q11EdgeS003G000082F01AtanP4 q11EdgeS003G000082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a1043d151bef5bf8 : q11EdgeS003G000082F01AtanP5 = N3.frac (562177553992595258301369525658000809316035522213081653179009097837272217936894747527294187510166528656616649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanP5_exact : (q11EdgeS003G000082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G000082F01AtanP5 = N3.frac (562177553992595258301369525658000809316035522213081653179009097837272217936894747527294187510166528656616649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a1043d151bef5bf8
  have hBridge2 : q11EdgeS003G000082F01AtanP4 = N3.frac (158452392574727852880910827736187604585587094709830545886900986061542592576229298510881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e523eaeaa3bbc213
  have hBridge3 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59564479373 : Int) * (59564479373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F01AtanDown ^ 2) = (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) := pow_two q11EdgeS003G000082F01AtanDown
  have hBridge10 : (q11EdgeS003G000082F01AtanDown ^ 2) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (158452392574727852880910827736187604585587094709830545886900986061542592576229298510881 : Int) * (3547927202976542473129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (562177553992595258301369525658000809316035522213081653179009097837272217936894747527294187510166528656616649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F01AtanP4 * (q11EdgeS003G000082F01AtanDown ^ 2)) = N3.frac (562177553992595258301369525658000809316035522213081653179009097837272217936894747527294187510166528656616649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (562177553992595258301369525658000809316035522213081653179009097837272217936894747527294187510166528656616649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (562177553992595258301369525658000809316035522213081653179009097837272217936894747527294187510166528656616649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F01AtanP4 * (q11EdgeS003G000082F01AtanDown ^ 2)) = q11EdgeS003G000082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F01AtanDown ^ 2) 4 q11EdgeS003G000082F01AtanP4 q11EdgeS003G000082F01AtanP5 q11EdgeS003G000082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_66c2d8379cfcbd4c : q11EdgeS003G000082F01AtanP6 = N3.frac (1994565036713142682417186155630595984504155175433432509380513926534182860848782131062307556128682401871447410998155370424136524721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanP6_exact : (q11EdgeS003G000082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G000082F01AtanP6 = N3.frac (1994565036713142682417186155630595984504155175433432509380513926534182860848782131062307556128682401871447410998155370424136524721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_66c2d8379cfcbd4c
  have hBridge2 : q11EdgeS003G000082F01AtanP5 = N3.frac (562177553992595258301369525658000809316035522213081653179009097837272217936894747527294187510166528656616649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a1043d151bef5bf8
  have hBridge3 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59564479373 : Int) * (59564479373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3547927202976542473129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F01AtanDown ^ 2) = (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanDown) := pow_two q11EdgeS003G000082F01AtanDown
  have hBridge10 : (q11EdgeS003G000082F01AtanDown ^ 2) = N3.frac (3547927202976542473129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (562177553992595258301369525658000809316035522213081653179009097837272217936894747527294187510166528656616649 : Int) * (3547927202976542473129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1994565036713142682417186155630595984504155175433432509380513926534182860848782131062307556128682401871447410998155370424136524721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F01AtanP5 * (q11EdgeS003G000082F01AtanDown ^ 2)) = N3.frac (1994565036713142682417186155630595984504155175433432509380513926534182860848782131062307556128682401871447410998155370424136524721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1994565036713142682417186155630595984504155175433432509380513926534182860848782131062307556128682401871447410998155370424136524721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1994565036713142682417186155630595984504155175433432509380513926534182860848782131062307556128682401871447410998155370424136524721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F01AtanP5 * (q11EdgeS003G000082F01AtanDown ^ 2)) = q11EdgeS003G000082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F01AtanDown ^ 2) 5 q11EdgeS003G000082F01AtanP5 q11EdgeS003G000082F01AtanP6 q11EdgeS003G000082F01AtanP5_exact hBridge19
def q11EdgeS003G000082F01AtanSeries : QI := ⟨((1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461 : Rat) / (6435 * 2 ^ 520)), ((1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G000082F01AtanShifted : QI := ⟨((1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461 : Rat) / (6435 * 2 ^ 520)), ((1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G000082F01AtanPositive : QI := ⟨((638953264697742467283255271465302402212709074750913986956336478958000144535694085783079040448301759730350851880065593538023814664861900794836295018124099417269983106151437401 : Rat) / (122737884521484375 * 2 ^ 520)), ((638953264698125626341805086641297218736440709969818834022420500027407841641030102921973680192515290350262393700866524892460501313825500375182329359879039601358972071760669607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G000082F01AtanValue : QI := ⟨((833801256947 : Rat) / 549755813888), ((208450314237 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_22973371fd40a4a8 : q11EdgeS003G000082F01AtanSeries.lo = N3.frac (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45677c715f40128d : q11EdgeS003G000082F01AtanSeries.hi = N3.frac (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanSeries_exact : atser q11EdgeS003G000082F01AtanRatio = q11EdgeS003G000082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082F01AtanRatio q11EdgeS003G000082F01AtanDown q11EdgeS003G000082F01AtanUp q11EdgeS003G000082F01AtanH0 q11EdgeS003G000082F01AtanP6 q11EdgeS003G000082F01AtanSeries
    q11EdgeS003G000082F01AtanDown_exact q11EdgeS003G000082F01AtanUp_exact q11EdgeS003G000082F01AtanH0_exact q11EdgeS003G000082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F01AtanDown = N3.frac (59564479373) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082F01AtanUp = N3.frac (29782239687) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G000082F01AtanH0 = N3.frac (1276965463002596322575183833172265100945724986293556348611934283645619789454322144238124118835998187562951613242980373700779) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ebee72f41abaa0e
  have hBridge7 : q11EdgeS003G000082F01AtanP6 = N3.frac (1994565036713142682417186155630595984504155175433432509380513926534182860848782131062307556128682401871447410998155370424136524721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_66c2d8379cfcbd4c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (59564479373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59564479373 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G000082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (59564479373 : Int) * (1276965463002596322575183833172265100945724986293556348611934283645619789454322144238124118835998187562951613242980373700779 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (76061782981051543301475191672672457760969398738613244849708756819841051190752574286168874876620614812958816506008578106343882419531567 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanH0) = N3.frac (76061782981051543301475191672672457760969398738613244849708756819841051190752574286168874876620614812958816506008578106343882419531567) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59564479373 : Int) * (1994565036713142682417186155630595984504155175433432509380513926534182860848782131062307556128682401871447410998155370424136524721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (118805227987406975024844374547759802326694378579895887039583250785184572394437412517831801004808942659939925910053878902677654288079909079933 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanP6) = N3.frac (118805227987406975024844374547759802326694378579895887039583250785184572394437412517831801004808942659939925910053878902677654288079909079933) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (118805227987406975024844374547759802326694378579895887039583250785184572394437412517831801004808942659939925910053878902677654288079909079933 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (118805227987406975024844374547759802326694378579895887039583250785184572394437412517831801004808942659939925910053878902677654288079909079933 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanP6) / (13 : Rat)) = N3.frac (118805227987406975024844374547759802326694378579895887039583250785184572394437412517831801004808942659939925910053878902677654288079909079933) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((76061782981051543301475191672672457760969398738613244849708756819841051190752574286168874876620614812958816506008578106343882419531567 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (118805227987406975024844374547759802326694378579895887039583250785184572394437412517831801004808942659939925910053878902677654288079909079933 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanH0) - ((q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanP6) / (13 : Rat))) = N3.frac (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((76061782981051543301475191672672457760969398738613244849708756819841051190752574286168874876620614812958816506008578106343882419531567 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (118805227987406975024844374547759802326694378579895887039583250785184572394437412517831801004808942659939925910053878902677654288079909079933 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1195389693312331320583147687580424340086937925523908277849490124041117925798066533993545541257684071779730028255324675103748645266133370275046699646755158718131 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanH0) + ((q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanP6) / (13 : Rat))) = N3.frac (1195389693312331320583147687580424340086937925523908277849490124041117925798066533993545541257684071779730028255324675103748645266133370275046699646755158718131) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29782239687 : Int) * 1099511627776 - (59564479373 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G000082F01AtanUp - q11EdgeS003G000082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1195389693312331320583147687580424340086937925523908277849490124041117925798066533993545541257684071779730028255324675103748645266133370275046699646755158718131 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanH0) + ((q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G000082F01AtanUp - q11EdgeS003G000082F01AtanDown)) = N3.frac (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G000082F01AtanSeries.lo = N3.frac (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22973371fd40a4a8
  have hBridge52 : q11EdgeS003G000082F01AtanSeries.hi = N3.frac (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45677c715f40128d
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanH0) - ((q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanP6) / (13 : Rat))) = q11EdgeS003G000082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanH0) + ((q11EdgeS003G000082F01AtanDown * q11EdgeS003G000082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G000082F01AtanUp - q11EdgeS003G000082F01AtanDown)) = q11EdgeS003G000082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7a8541208ea044f0 : q11EdgeS003G000082F01AtanShifted.lo = N3.frac (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7156b39cf4a5789 : q11EdgeS003G000082F01AtanShifted.hi = N3.frac (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanShifted_exact : atanS q11EdgeS003G000082F01AtanReduced = q11EdgeS003G000082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082F01AtanReduced q11EdgeS003G000082F01AtanRatio q11EdgeS003G000082F01AtanIndex q11EdgeS003G000082F01AtanSeries q11EdgeS003G000082F01AtanShifted
    q11EdgeS003G000082F01AtanIndex_exact q11EdgeS003G000082F01AtanRatio_exact q11EdgeS003G000082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F01AtanSeries.lo = N3.frac (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22973371fd40a4a8
  have hBridge5 : q11EdgeS003G000082F01AtanSeries.hi = N3.frac (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45677c715f40128d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G000082F01AtanSeries.lo) = N3.frac (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G000082F01AtanSeries.hi) = N3.frac (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G000082F01AtanShifted.lo = N3.frac (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a8541208ea044f0
  have hBridge17 : q11EdgeS003G000082F01AtanShifted.hi = N3.frac (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7156b39cf4a5789
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G000082F01AtanSeries.lo) = q11EdgeS003G000082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G000082F01AtanSeries.hi) = q11EdgeS003G000082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G000082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_49a9aa496df0d1e8 : q11EdgeS003G000082F01AtanPositive.lo = N3.frac (638953264697742467283255271465302402212709074750913986956336478958000144535694085783079040448301759730350851880065593538023814664861900794836295018124099417269983106151437401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71984d0108fdcc09 : q11EdgeS003G000082F01AtanPositive.hi = N3.frac (638953264698125626341805086641297218736440709969818834022420500027407841641030102921973680192515290350262393700866524892460501313825500375182329359879039601358972071760669607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F01AtanPositive_exact : atanP q11EdgeS003G000082F01AtanMagnitude = q11EdgeS003G000082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082F01AtanMagnitude q11EdgeS003G000082F01AtanReduced q11EdgeS003G000082F01AtanShifted q11EdgeS003G000082F01AtanPositive
    q11EdgeS003G000082F01AtanReduced_exact q11EdgeS003G000082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F01AtanMagnitude = N3.frac (19589979097008654019549) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (1 : Int) * 1061259268550000000000 < (19589979097008654019549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18528719828458654019548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082F01AtanShifted.lo = N3.frac (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a8541208ea044f0
  have hBridge24 : q11EdgeS003G000082F01AtanShifted.hi = N3.frac (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7156b39cf4a5789
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1195389693332419772504431097589364918260656950701400506897539213396896600833255801132850733023158241552943599089738161405514896884465577998542919762701136000691 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (638953264697742467283255271465302402212709074750913986956336478958000144535694085783079040448301759730350851880065593538023814664861900794836295018124099417269983106151437401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082F01AtanShifted.hi) = N3.frac (638953264697742467283255271465302402212709074750913986956336478958000144535694085783079040448301759730350851880065593538023814664861900794836295018124099417269983106151437401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1195389693312331202965971980047519065491007123241703974422055329944189756610648256660818870764645679126247033494471441763221994312793256624168954447645169584461 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (638953264698125626341805086641297218736440709969818834022420500027407841641030102921973680192515290350262393700866524892460501313825500375182329359879039601358972071760669607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082F01AtanShifted.lo) = N3.frac (638953264698125626341805086641297218736440709969818834022420500027407841641030102921973680192515290350262393700866524892460501313825500375182329359879039601358972071760669607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082F01AtanPositive.lo = N3.frac (638953264697742467283255271465302402212709074750913986956336478958000144535694085783079040448301759730350851880065593538023814664861900794836295018124099417269983106151437401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49a9aa496df0d1e8
  have hBridge46 : q11EdgeS003G000082F01AtanPositive.hi = N3.frac (638953264698125626341805086641297218736440709969818834022420500027407841641030102921973680192515290350262393700866524892460501313825500375182329359879039601358972071760669607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71984d0108fdcc09
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (638953264697742467283255271465302402212709074750913986956336478958000144535694085783079040448301759730350851880065593538023814664861900794836295018124099417269983106151437401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (638953264697742467283255271465302402212709074750913986956336478958000144535694085783079040448301759730350851880065593538023814664861900794836295018124099417269983106151437401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082F01AtanShifted.hi) = q11EdgeS003G000082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (638953264698125626341805086641297218736440709969818834022420500027407841641030102921973680192515290350262393700866524892460501313825500375182329359879039601358972071760669607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (638953264698125626341805086641297218736440709969818834022420500027407841641030102921973680192515290350262393700866524892460501313825500375182329359879039601358972071760669607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082F01AtanShifted.lo) = q11EdgeS003G000082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082F01AtanValue_exact : atanI q11EdgeS003G000082F01AtanArgument = q11EdgeS003G000082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082F01AtanArgument q11EdgeS003G000082F01AtanMagnitude q11EdgeS003G000082F01AtanPositive q11EdgeS003G000082F01AtanValue
    q11EdgeS003G000082F01AtanMagnitude_exact q11EdgeS003G000082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F01AtanArgument = N3.frac (19589979097008654019549) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (0 : Int) * 1061259268550000000000 ≤ (19589979097008654019549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19589979097008654019549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082F01AtanPositive.lo = N3.frac (638953264697742467283255271465302402212709074750913986956336478958000144535694085783079040448301759730350851880065593538023814664861900794836295018124099417269983106151437401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49a9aa496df0d1e8
  have hBridge10 : q11EdgeS003G000082F01AtanPositive.hi = N3.frac (638953264698125626341805086641297218736440709969818834022420500027407841641030102921973680192515290350262393700866524892460501313825500375182329359879039601358972071760669607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71984d0108fdcc09
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1667602513894 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (638953264697742467283255271465302402212709074750913986956336478958000144535694085783079040448301759730350851880065593538023814664861900794836295018124099417269983106151437401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 294262615924902166588246058410932041142130459487366932019589870835663374666606724984072340792929768805733748151839547128537064072109557338425673950680638308587535535676850176 rfl
  have hInt13 : (638953264697742467283255271465302402212709074750913986956336478958000144535694085783079040448301759730350851880065593538023814664861900794836295018124099417269983106151437401 : Int) * 1099511627776 < ((1667602513894 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 127022755311331292082451455570779969748151371838375506386909728238309044930674890229404520089414096219585368095377434010349196845345892747537707550072052891412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G000082F01AtanPositive.lo) = N3.frac (1667602513894) 1099511627776 := root129_rdn_cert (1667602513894 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1667602513896 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (638953264698125626341805086641297218736440709969818834022420500027407841641030102921973680192515290350262393700866524892460501313825500375182329359879039601358972071760669607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 294265084851895682059557180575852003576167113848004341621027592233258494896004736291918808733543608299145561478140302923664881113192823701833258747125300323696921888300204031 rfl
  have hInt17 : (638953264698125626341805086641297218736440709969818834022420500027407841641030102921973680192515290350262393700866524892460501313825500375182329359879039601358972071760669607 : Int) * 1099511627776 ≤ (1667602513896 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 127020286384337776611140333405860007314114717477738096785472006840713924701276878921558052148800256726173554769076678215221379804262626384130122753627390876303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G000082F01AtanPositive.hi) = N3.frac (1667602513896) 1099511627776 := root129_rup_cert (1667602513896 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082F01AtanValue.lo = N3.frac (833801256947) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G000082F01AtanValue.hi = N3.frac (208450314237) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667602513894 : Int) * 549755813888 = (833801256947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082F01AtanPositive.lo) = q11EdgeS003G000082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667602513896 : Int) * 137438953472 = (208450314237 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082F01AtanPositive.hi) = q11EdgeS003G000082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082F01 : EV := ⟨⟨((235265193653 : Rat) / 137438953472), ((1882121549229 : Rat) / 1099511627776)⟩, ⟨((2987354211589 : Rat) / 2199023255552), ((2987354211591 : Rat) / 2199023255552)⟩, ⟨((833801256947 : Rat) / 549755813888), ((208450314237 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G000082F01AtU_exact : edge q11EdgeS003G000082F01U q11EdgeS003G000082Y = q11EdgeS003G000082F01 := by
  refine q11Edge082_exact q11EdgeS003G000082F01U q11EdgeS003G000082Y q11EdgeS003G000082F01LogArgument q11EdgeS003G000082F01AtanArgument q11EdgeS003G000082F01LogValue q11EdgeS003G000082F01AtanValue q11EdgeS003G000082F01
    q11EdgeS003G000082F01LogArgument_exact q11EdgeS003G000082F01AtanArgument_exact q11EdgeS003G000082F01LogValue_exact q11EdgeS003G000082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F01U = N3.frac (19589979097008654019549) (5042953842797936005000) := rfl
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
  have hInt18 : (0 : Int) * 5042953842797936005000 ≤ (19589979097008654019549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19589979097008654019549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082F01LogValue.lo = N3.frac (2987354211589) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G000082F01LogValue.hi = N3.frac (2987354211591) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2987354211589 : Int) * (2199023255552 : Int) = (2987354211589 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.lo) = N3.frac (2987354211589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2987354211591 : Int) * (2199023255552 : Int) = (2987354211591 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.hi) = N3.frac (2987354211591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082F01AtanValue.lo = N3.frac (833801256947) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G000082F01AtanValue.hi = N3.frac (208450314237) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2987354211589 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (788330956037 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.lo) - (1 : Rat)) = N3.frac (788330956037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19589979097008654019549 : Int) * (788330956037 : Int) * (11089572776987986062221256949760000 : Int) = (15443386950289678190093626057567313 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.lo) - (1 : Rat))) = N3.frac (15443386950289678190093626057567313) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (833801256947 : Int) * (4331864366010932055555178496 : Int) = (1382623925099443478307578125 : Int) * 1008590768559587201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082F01AtanValue.lo) = N3.frac (1382623925099443478307578125) (4331864366010932055555178496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15443386950289678190093626057567313 : Int) * 4331864366010932055555178496 + (1382623925099443478307578125 : Int) * 11089572776987986062221256949760000) * (11089572776987986062221256949760000 : Int) = (18982904198544253494561026057567313 : Int) * 11089572776987986062221256949760000 * 4331864366010932055555178496 := rfl
  have hBridge57 : ((q11EdgeS003G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F01AtanValue.lo)) = N3.frac (18982904198544253494561026057567313) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2987354211591 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (788330956039 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.hi) - (1 : Rat)) = N3.frac (788330956039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19589979097008654019549 : Int) * (788330956039 : Int) * (11089572776987986062221256949760000 : Int) = (15443386950328858148287643365606411 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.hi) - (1 : Rat))) = N3.frac (15443386950328858148287643365606411) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1082966091502733013888794624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (208450314237 : Int) * (1082966091502733013888794624 : Int) = (345655981275275423978671875 : Int) * 1008590768559587201 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082F01AtanValue.hi) = N3.frac (345655981275275423978671875) (1082966091502733013888794624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082966091502733013888794624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (270477384804585025907835535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15443386950328858148287643365606411 : Int) * 1082966091502733013888794624 + (345655981275275423978671875 : Int) * 11089572776987986062221256949760000) * (270477384804585025907835535360000 : Int) = (462997663380187280239737643063571 : Int) * 11089572776987986062221256949760000 * 1082966091502733013888794624 := rfl
  have hBridge77 : ((q11EdgeS003G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F01AtanValue.hi)) = N3.frac (462997663380187280239737643063571) (270477384804585025907835535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11089572776987986062221256949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1882121549224 : Int) * 11089572776987986062221256949760000 ≤ (18982904198544253494561026057567313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 332665511978734177720264334245888 rfl
  have hInt80 : (18982904198544253494561026057567313 : Int) * 1099511627776 < ((1882121549224 : Int)+1) * 11089572776987986062221256949760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10756907265009251884500992615514111 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F01AtanValue.lo))) = N3.frac (1882121549224) 1099511627776 := root129_rdn_cert (1882121549224 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (270477384804585025907835535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1882121549229 : Int)-1) * 270477384804585025907835535360000 < (462997663380187280239737643063571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90747844818280488014650955268095 rfl
  have hInt84 : (462997663380187280239737643063571 : Int) * 1099511627776 ≤ (1882121549229 : Int) * 270477384804585025907835535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179729539986304537893184580091904 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F01AtanValue.hi))) = N3.frac (1882121549229) 1099511627776 := root129_rup_cert (1882121549229 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082F01.g.lo = N3.frac (235265193653) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1882121549224 : Int) * 137438953472 = (235265193653 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F01AtanValue.lo))) = q11EdgeS003G000082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082F01.g.hi = N3.frac (1882121549229) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1882121549229 : Int) * 1099511627776 = (1882121549229 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F01AtanValue.hi))) = q11EdgeS003G000082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082F01.l.lo = N3.frac (2987354211589) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2987354211589 : Int) * 2199023255552 = (2987354211589 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.lo) = q11EdgeS003G000082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082F01.l.hi = N3.frac (2987354211591) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2987354211591 : Int) * 2199023255552 = (2987354211591 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F01LogValue.hi) = q11EdgeS003G000082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082F01.a.lo = N3.frac (833801256947) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (833801256947 : Int) * 549755813888 = (833801256947 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G000082F01AtanValue.lo = q11EdgeS003G000082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082F01.a.hi = N3.frac (208450314237) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (208450314237 : Int) * 137438953472 = (208450314237 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G000082F01AtanValue.hi = q11EdgeS003G000082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082F01_exact : edge (q11EdgeS003G000082X + frequencyEdge 1) q11EdgeS003G000082Y = q11EdgeS003G000082F01 := by
  rw [q11EdgeS003G000082F01U_exact]
  exact q11EdgeS003G000082F01AtU_exact

end Li2Lean.P0.Q11Data
end
