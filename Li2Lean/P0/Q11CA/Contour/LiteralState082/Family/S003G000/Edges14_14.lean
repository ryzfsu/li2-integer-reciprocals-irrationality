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
def q11EdgeS003G000082E0U : Rat := ((12025548332811750012049 : Rat) / 5042953842797936005000)
def q11EdgeS003G000082E0LogArgument : Rat := ((145740083939874741250555101786597551645178401 : Rat) / 25431383460590469848806464288075360025000000)
def q11EdgeS003G000082E0AtanArgument : Rat := ((12025548332811750012049 : Rat) / 1061259268550000000000)
theorem q11EdgeS003G000082E0U_exact : q11EdgeS003G000082X = q11EdgeS003G000082E0U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : q11EdgeS003G000082E0U = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12025548332811750012049 : Int) * 5042953842797936005000 = (12025548332811750012049 : Int) * 5042953842797936005000 := rfl
  have hBridge6 : q11EdgeS003G000082X = q11EdgeS003G000082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G000082E0LogArgument_exact : q11EdgeS003G000082E0U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082E0LogArgument := by
  have hBridge1 : q11EdgeS003G000082E0U = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hInt2 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12025548332811750012049 : Int) * (12025548332811750012049 : Int) * (25431383460590469848806464288075360025000000 : Int) = (144613812704791460231452601786597551645178401 : Int) * 5042953842797936005000 * 5042953842797936005000 := rfl
  have hBridge6 : (q11EdgeS003G000082E0U * q11EdgeS003G000082E0U) = N3.frac (144613812704791460231452601786597551645178401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0U ^ 2) = (q11EdgeS003G000082E0U * q11EdgeS003G000082E0U) := pow_two q11EdgeS003G000082E0U
  have hBridge8 : (q11EdgeS003G000082E0U ^ 2) = N3.frac (144613812704791460231452601786597551645178401) (25431383460590469848806464288075360025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144613812704791460231452601786597551645178401 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 25431383460590469848806464288075360025000000) * (25431383460590469848806464288075360025000000 : Int) = (145740083939874741250555101786597551645178401 : Int) * 25431383460590469848806464288075360025000000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082E0U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (145740083939874741250555101786597551645178401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082E0LogArgument = N3.frac (145740083939874741250555101786597551645178401) (25431383460590469848806464288075360025000000) := rfl
  have hInt23 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145740083939874741250555101786597551645178401 : Int) * 25431383460590469848806464288075360025000000 = (145740083939874741250555101786597551645178401 : Int) * 25431383460590469848806464288075360025000000 := rfl
  have hBridge26 : ((q11EdgeS003G000082E0U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082E0AtanArgument_exact : q11EdgeS003G000082E0U / q11EdgeS003G000082Y = q11EdgeS003G000082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G000082E0U = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12025548332811750012049 : Int) * 1008590768559587201 * (1061259268550000000000 : Int) = (12025548332811750012049 : Int) * 5042953842797936005000 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082E0U / q11EdgeS003G000082Y) = N3.frac (12025548332811750012049) (1061259268550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082E0AtanArgument = N3.frac (12025548332811750012049) (1061259268550000000000) := rfl
  have hInt10 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12025548332811750012049 : Int) * 1061259268550000000000 = (12025548332811750012049 : Int) * 1061259268550000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082E0U / q11EdgeS003G000082Y) = q11EdgeS003G000082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082E0LogK : Int := 3
def q11EdgeS003G000082E0LogDown : Rat := ((787623868227 : Rat) / 1099511627776)
def q11EdgeS003G000082E0LogUp : Rat := ((196905967057 : Rat) / 274877906944)
def q11EdgeS003G000082E0LogY : Rat := ((-311887759549 : Rat) / 1887135496003)
theorem q11EdgeS003G000082E0LogK_exact : logRed q11EdgeS003G000082E0LogArgument = q11EdgeS003G000082E0LogK := by
  have hBridge1 : q11EdgeS003G000082E0LogArgument = N3.frac (145740083939874741250555101786597551645178401) (25431383460590469848806464288075360025000000) := rfl
  have hInt2 : (25431383460590469848806464288075360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9398802387477086228910589933618358827381601 : Int) * 145740083939874741250555101786597551645178401 + (-53861884903268327760862141368689315918304294 : Int) * 25431383460590469848806464288075360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082E0LogArgument.num = (145740083939874741250555101786597551645178401 : Int) ∧ q11EdgeS003G000082E0LogArgument.den = (25431383460590469848806464288075360025000000 : Nat) := N3.canonical hInt2 (9398802387477086228910589933618358827381601) (-53861884903268327760862141368689315918304294) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145740083939874741250555101786597551645178401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145740083939874741250555101786597551645178401 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145740083939874741250555101786597551645178401 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (145740083939874741250555101786597551645178401 : Int) * 1 * (101725533842361879395225857152301440100000000 : Int) = (145740083939874741250555101786597551645178401 : Int) * 25431383460590469848806464288075360025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082E0LogArgument / pow2z (2 : Int)) = N3.frac (145740083939874741250555101786597551645178401) (101725533842361879395225857152301440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101725533842361879395225857152301440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101725533842361879395225857152301440099999999 rfl
  have hInt41 : (4 : Int) * 101725533842361879395225857152301440100000000 < (145740083939874741250555101786597551645178401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30318116450176706170761876750586894535535202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G000082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G000082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145740083939874741250555101786597551645178401 : Int) - (Nat.log2 25431383460590469848806464288075360025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G000082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G000082E0LogDown_exact : rdn (q11EdgeS003G000082E0LogArgument / pow2z q11EdgeS003G000082E0LogK) = q11EdgeS003G000082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G000082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G000082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E0LogArgument = N3.frac (145740083939874741250555101786597551645178401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203451067684723758790451714304602880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145740083939874741250555101786597551645178401 : Int) * 1 * (203451067684723758790451714304602880200000000 : Int) = (145740083939874741250555101786597551645178401 : Int) * 25431383460590469848806464288075360025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E0LogArgument / pow2z q11EdgeS003G000082E0LogK) = N3.frac (145740083939874741250555101786597551645178401) (203451067684723758790451714304602880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203451067684723758790451714304602880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (787623868227 : Int) * 203451067684723758790451714304602880200000000 ≤ (145740083939874741250555101786597551645178401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187228291477779895708449935796863060026866176 rfl
  have hInt18 : (145740083939874741250555101786597551645178401 : Int) * 1099511627776 < ((787623868227 : Int)+1) * 203451067684723758790451714304602880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16222776206943863082001778507739820173133823 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082E0LogArgument / pow2z q11EdgeS003G000082E0LogK)) = N3.frac (787623868227) 1099511627776 := root129_rdn_cert (787623868227 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082E0LogDown = N3.frac (787623868227) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787623868227 : Int) * 1099511627776 = (787623868227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082E0LogArgument / pow2z q11EdgeS003G000082E0LogK)) = q11EdgeS003G000082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082E0LogUp_exact : rup (q11EdgeS003G000082E0LogArgument / pow2z q11EdgeS003G000082E0LogK) = q11EdgeS003G000082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G000082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G000082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E0LogArgument = N3.frac (145740083939874741250555101786597551645178401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203451067684723758790451714304602880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145740083939874741250555101786597551645178401 : Int) * 1 * (203451067684723758790451714304602880200000000 : Int) = (145740083939874741250555101786597551645178401 : Int) * 25431383460590469848806464288075360025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E0LogArgument / pow2z q11EdgeS003G000082E0LogK) = N3.frac (145740083939874741250555101786597551645178401) (203451067684723758790451714304602880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203451067684723758790451714304602880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((787623868228 : Int)-1) * 203451067684723758790451714304602880200000000 < (145740083939874741250555101786597551645178401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187228291477779895708449935796863060026866175 rfl
  have hInt18 : (145740083939874741250555101786597551645178401 : Int) * 1099511627776 ≤ (787623868228 : Int) * 203451067684723758790451714304602880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16222776206943863082001778507739820173133824 rfl
  have hBridge19 : (rup (q11EdgeS003G000082E0LogArgument / pow2z q11EdgeS003G000082E0LogK)) = N3.frac (787623868228) 1099511627776 := root129_rup_cert (787623868228 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082E0LogUp = N3.frac (196905967057) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787623868228 : Int) * 274877906944 = (196905967057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082E0LogArgument / pow2z q11EdgeS003G000082E0LogK)) = q11EdgeS003G000082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082E0LogY_exact : logCoordinate q11EdgeS003G000082E0LogDown = q11EdgeS003G000082E0LogY := by
  have hBridge1 : q11EdgeS003G000082E0LogDown = N3.frac (787623868227) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((787623868227 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-311887759549 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082E0LogDown - (1 : Rat)) = N3.frac (-311887759549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((787623868227 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1887135496003 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082E0LogDown + (1 : Rat)) = N3.frac (1887135496003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-311887759549 : Int) * 1099511627776 * (1887135496003 : Int) = (-311887759549 : Int) * 1099511627776 * (1887135496003 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082E0LogDown - (1 : Rat)) / (q11EdgeS003G000082E0LogDown + (1 : Rat))) = N3.frac (-311887759549) (1887135496003) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082E0LogDown = ((q11EdgeS003G000082E0LogDown - (1 : Rat)) / (q11EdgeS003G000082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082E0LogDown = N3.frac (-311887759549) (1887135496003) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt23 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-311887759549 : Int) * 1887135496003 = (-311887759549 : Int) * 1887135496003 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082E0LogDown = q11EdgeS003G000082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082E0LogH0 : Rat := ((2003253127421655355804605018812147924078044073560646669383694884563080255333806871216049490788529980385191388432521073278030412 : Rat) / 1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785)
def q11EdgeS003G000082E0LogH1 : Rat := ((188888712178253450265818853958211288052512534468813900995268106134175310904110070186364315852526853827 : Rat) / 557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865)
def q11EdgeS003G000082E0LogH2 : Rat := ((31924477438865065886290270717146561898048836986575811500072539920859992191072 : Rat) / 156502666064571263909709074684945137006066134005646850260391941149721329645985)
def q11EdgeS003G000082E0LogH3 : Rat := ((1282859529068462974706410358555129602614025127177375 : Rat) / 8789123537221109379341964243813346277579195814680133)
def q11EdgeS003G000082E0LogH4 : Rat := ((40049549954027830684886708 : Rat) / 352566757647174394068624891)
def q11EdgeS003G000082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082E0LogP1 : Rat := ((97273974556494840683401 : Rat) / 3561280380274488828976009)
def q11EdgeS003G000082E0LogP2 : Rat := ((9462226126017605637229089918391860768716926801 : Rat) / 12682717946928007762398216802039460718007497568081)
def q11EdgeS003G000082E0LogP3 : Rat := ((920428343430037314806558007784770133796879246108696400616123332730201 : Rat) / 45166714592949859714201753155828322368273054547084228069377183592993168729)
def q11EdgeS003G000082E0LogP4 : Rat := ((89533723259890144917108255704483588059955112189309537616927064788165605434193270373992093601 : Rat) / 160851334521329780321251534874320540907532920113141147843863279024877653436763516497843129230022561)
def q11EdgeS003G000082E0LogP5 : Rat := ((8709301118330804260827301243338445175813164701020398168834229731992472138605400386236354634333825830610089599017001 : Rat) / 572836701771780332619771290749509863027402144474222434410923637890705856102502287036614251854497601490397989899113597739049)
def q11EdgeS003G000082E0LogP6 : Rat := ((847188335389362715376071197403468824929542822946431716728715358803601493214301210481402681624575684938466165444050001087369970832657500401 : Rat) / 2040032107120989811692480781267329711701745221075944289848386941157298013438032075157005109302547916692769832319318182053292944964318973260263475441)
theorem q11EdgeS003G000082E0LogH6_exact : hsum (q11EdgeS003G000082E0LogY ^ 2) 6 0 = q11EdgeS003G000082E0LogH6 := by
  have hBridge1 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt2 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge6 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge8 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082E0LogH5_exact : hsum (q11EdgeS003G000082E0LogY ^ 2) 5 1 = q11EdgeS003G000082E0LogH5 := by
  have hBridge1 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt2 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge6 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge8 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97273974556494840683401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3561280380274488828976009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH6)) = q11EdgeS003G000082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082E0LogY ^ 2) 5 0 q11EdgeS003G000082E0LogH6 q11EdgeS003G000082E0LogH5 q11EdgeS003G000082E0LogH6_exact hBridge32
theorem q11EdgeS003G000082E0LogH4_exact : hsum (q11EdgeS003G000082E0LogY ^ 2) 4 2 = q11EdgeS003G000082E0LogH4 := by
  have hBridge1 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt2 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge6 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge8 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E0LogH4 = N3.frac (40049549954027830684886708) (352566757647174394068624891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39174084183019377118736099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97273974556494840683401 : Int) * (1 : Int) * (39174084183019377118736099 : Int) = (97273974556494840683401 : Int) * 3561280380274488828976009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH5) = N3.frac (97273974556494840683401) (39174084183019377118736099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39174084183019377118736099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352566757647174394068624891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39174084183019377118736099 + (97273974556494840683401 : Int) * 9) * (352566757647174394068624891 : Int) = (40049549954027830684886708 : Int) * 9 * 39174084183019377118736099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH5)) = N3.frac (40049549954027830684886708) (352566757647174394068624891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352566757647174394068624891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352566757647174394068624891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40049549954027830684886708 : Int) * 352566757647174394068624891 = (40049549954027830684886708 : Int) * 352566757647174394068624891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH5)) = q11EdgeS003G000082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082E0LogY ^ 2) 4 1 q11EdgeS003G000082E0LogH5 q11EdgeS003G000082E0LogH4 q11EdgeS003G000082E0LogH5_exact hBridge32
theorem q11EdgeS003G000082E0LogH3_exact : hsum (q11EdgeS003G000082E0LogY ^ 2) 3 3 = q11EdgeS003G000082E0LogH3 := by
  have hBridge1 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt2 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge6 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge8 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E0LogH3 = N3.frac (1282859529068462974706410358555129602614025127177375) (8789123537221109379341964243813346277579195814680133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082E0LogH4 = N3.frac (40049549954027830684886708) (352566757647174394068624891) := rfl
  have hInt19 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352566757647174394068624891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1255589076745872768477423463401906611082742259240019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97273974556494840683401 : Int) * (40049549954027830684886708 : Int) * (1255589076745872768477423463401906611082742259240019 : Int) = (3895778903227172318426699307603284504468981133908 : Int) * 3561280380274488828976009 * 352566757647174394068624891 := rfl
  have hBridge23 : ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH4) = N3.frac (3895778903227172318426699307603284504468981133908) (1255589076745872768477423463401906611082742259240019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1255589076745872768477423463401906611082742259240019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8789123537221109379341964243813346277579195814680133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1255589076745872768477423463401906611082742259240019 + (3895778903227172318426699307603284504468981133908 : Int) * 7) * (8789123537221109379341964243813346277579195814680133 : Int) = (1282859529068462974706410358555129602614025127177375 : Int) * 7 * 1255589076745872768477423463401906611082742259240019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH4)) = N3.frac (1282859529068462974706410358555129602614025127177375) (8789123537221109379341964243813346277579195814680133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8789123537221109379341964243813346277579195814680133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8789123537221109379341964243813346277579195814680133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1282859529068462974706410358555129602614025127177375 : Int) * 8789123537221109379341964243813346277579195814680133 = (1282859529068462974706410358555129602614025127177375 : Int) * 8789123537221109379341964243813346277579195814680133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH4)) = q11EdgeS003G000082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082E0LogY ^ 2) 3 2 q11EdgeS003G000082E0LogH4 q11EdgeS003G000082E0LogH3 q11EdgeS003G000082E0LogH4_exact hBridge32
theorem q11EdgeS003G000082E0LogH2_exact : hsum (q11EdgeS003G000082E0LogY ^ 2) 2 4 = q11EdgeS003G000082E0LogH2 := by
  have hBridge1 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt2 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge6 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge8 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E0LogH2 = N3.frac (31924477438865065886290270717146561898048836986575811500072539920859992191072) (156502666064571263909709074684945137006066134005646850260391941149721329645985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082E0LogH3 = N3.frac (1282859529068462974706410358555129602614025127177375) (8789123537221109379341964243813346277579195814680133) := rfl
  have hInt19 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8789123537221109379341964243813346277579195814680133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31300533212914252781941814936989027401213226801129370052078388229944265929197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97273974556494840683401 : Int) * (1282859529068462974706410358555129602614025127177375 : Int) * (31300533212914252781941814936989027401213226801129370052078388229944265929197 : Int) = (124788845190162620869691156031506899367122037089288289598830338183145252375 : Int) * 3561280380274488828976009 * 8789123537221109379341964243813346277579195814680133 := rfl
  have hBridge23 : ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH3) = N3.frac (124788845190162620869691156031506899367122037089288289598830338183145252375) (31300533212914252781941814936989027401213226801129370052078388229944265929197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31300533212914252781941814936989027401213226801129370052078388229944265929197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156502666064571263909709074684945137006066134005646850260391941149721329645985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31300533212914252781941814936989027401213226801129370052078388229944265929197 + (124788845190162620869691156031506899367122037089288289598830338183145252375 : Int) * 5) * (156502666064571263909709074684945137006066134005646850260391941149721329645985 : Int) = (31924477438865065886290270717146561898048836986575811500072539920859992191072 : Int) * 5 * 31300533212914252781941814936989027401213226801129370052078388229944265929197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH3)) = N3.frac (31924477438865065886290270717146561898048836986575811500072539920859992191072) (156502666064571263909709074684945137006066134005646850260391941149721329645985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156502666064571263909709074684945137006066134005646850260391941149721329645985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156502666064571263909709074684945137006066134005646850260391941149721329645985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31924477438865065886290270717146561898048836986575811500072539920859992191072 : Int) * 156502666064571263909709074684945137006066134005646850260391941149721329645985 = (31924477438865065886290270717146561898048836986575811500072539920859992191072 : Int) * 156502666064571263909709074684945137006066134005646850260391941149721329645985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH3)) = q11EdgeS003G000082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082E0LogY ^ 2) 2 3 q11EdgeS003G000082E0LogH3 q11EdgeS003G000082E0LogH2 q11EdgeS003G000082E0LogH3_exact hBridge32
theorem q11EdgeS003G000082E0LogH1_exact : hsum (q11EdgeS003G000082E0LogY ^ 2) 1 5 = q11EdgeS003G000082E0LogH1 := by
  have hBridge1 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt2 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge6 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge8 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E0LogH1 = N3.frac (188888712178253450265818853958211288052512534468813900995268106134175310904110070186364315852526853827) (557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082E0LogH2 = N3.frac (31924477438865065886290270717146561898048836986575811500072539920859992191072) (156502666064571263909709074684945137006066134005646850260391941149721329645985) := rfl
  have hInt19 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156502666064571263909709074684945137006066134005646850260391941149721329645985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97273974556494840683401 : Int) * (31924477438865065886290270717146561898048836986575811500072539920859992191072 : Int) * (557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865 : Int) = (3105420806117553994773331178371063304312011738135875235606018860441621184648208631355501591850795872 : Int) * 3561280380274488828976009 * 156502666064571263909709074684945137006066134005646850260391941149721329645985 := rfl
  have hBridge23 : ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH2) = N3.frac (3105420806117553994773331178371063304312011738135875235606018860441621184648208631355501591850795872) (557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865 + (3105420806117553994773331178371063304312011738135875235606018860441621184648208631355501591850795872 : Int) * 3) * (557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865 : Int) = (188888712178253450265818853958211288052512534468813900995268106134175310904110070186364315852526853827 : Int) * 3 * 557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH2)) = N3.frac (188888712178253450265818853958211288052512534468813900995268106134175310904110070186364315852526853827) (557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (188888712178253450265818853958211288052512534468813900995268106134175310904110070186364315852526853827 : Int) * 557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865 = (188888712178253450265818853958211288052512534468813900995268106134175310904110070186364315852526853827 : Int) * 557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH2)) = q11EdgeS003G000082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082E0LogY ^ 2) 1 4 q11EdgeS003G000082E0LogH2 q11EdgeS003G000082E0LogH1 q11EdgeS003G000082E0LogH2_exact hBridge32
theorem q11EdgeS003G000082E0LogH0_exact : hsum (q11EdgeS003G000082E0LogY ^ 2) 0 6 = q11EdgeS003G000082E0LogH0 := by
  have hBridge1 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt2 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge6 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge8 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E0LogH0 = N3.frac (2003253127421655355804605018812147924078044073560646669383694884563080255333806871216049490788529980385191388432521073278030412) (1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082E0LogH1 = N3.frac (188888712178253450265818853958211288052512534468813900995268106134175310904110070186364315852526853827) (557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865) := rfl
  have hInt19 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97273974556494840683401 : Int) * (188888712178253450265818853958211288052512534468813900995268106134175310904110070186364315852526853827 : Int) * (1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785 : Int) = (18373955782436503277097496365096248688095642957465934149844479271784463938636446634181108112695791220962353432092457112225627 : Int) * 3561280380274488828976009 * 557349874116407688813136568339520674244601568192034077278986261821201069158385584665026442782028173865 := rfl
  have hBridge23 : ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH1) = N3.frac (18373955782436503277097496365096248688095642957465934149844479271784463938636446634181108112695791220962353432092457112225627) (1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785 + (18373955782436503277097496365096248688095642957465934149844479271784463938636446634181108112695791220962353432092457112225627 : Int) * 1) * (1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785 : Int) = (2003253127421655355804605018812147924078044073560646669383694884563080255333806871216049490788529980385191388432521073278030412 : Int) * 1 * 1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH1)) = N3.frac (2003253127421655355804605018812147924078044073560646669383694884563080255333806871216049490788529980385191388432521073278030412) (1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2003253127421655355804605018812147924078044073560646669383694884563080255333806871216049490788529980385191388432521073278030412 : Int) * 1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785 = (2003253127421655355804605018812147924078044073560646669383694884563080255333806871216049490788529980385191388432521073278030412 : Int) * 1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082E0LogY ^ 2) * q11EdgeS003G000082E0LogH1)) = q11EdgeS003G000082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082E0LogY ^ 2) 0 5 q11EdgeS003G000082E0LogH1 q11EdgeS003G000082E0LogH0 q11EdgeS003G000082E0LogH1_exact hBridge32
theorem q11EdgeS003G000082E0LogP0_exact : (q11EdgeS003G000082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082E0LogP0 := by
  have hBridge1 : q11EdgeS003G000082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082E0LogP1_exact : (q11EdgeS003G000082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082E0LogP1 := by
  have hBridge1 : q11EdgeS003G000082E0LogP1 = N3.frac (97273974556494840683401) (3561280380274488828976009) := rfl
  have hBridge2 : q11EdgeS003G000082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt4 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge8 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge10 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (97273974556494840683401 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1 * 3561280380274488828976009 := rfl
  have hBridge15 : (q11EdgeS003G000082E0LogP0 * (q11EdgeS003G000082E0LogY ^ 2)) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97273974556494840683401 : Int) * 3561280380274488828976009 = (97273974556494840683401 : Int) * 3561280380274488828976009 := rfl
  have hBridge19 : (q11EdgeS003G000082E0LogP0 * (q11EdgeS003G000082E0LogY ^ 2)) = q11EdgeS003G000082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E0LogY ^ 2) 0 q11EdgeS003G000082E0LogP0 q11EdgeS003G000082E0LogP1 q11EdgeS003G000082E0LogP0_exact hBridge19
theorem q11EdgeS003G000082E0LogP2_exact : (q11EdgeS003G000082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082E0LogP2 := by
  have hBridge1 : q11EdgeS003G000082E0LogP2 = N3.frac (9462226126017605637229089918391860768716926801) (12682717946928007762398216802039460718007497568081) := rfl
  have hBridge2 : q11EdgeS003G000082E0LogP1 = N3.frac (97273974556494840683401) (3561280380274488828976009) := rfl
  have hBridge3 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt4 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge8 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge10 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge9.trans hBridge8
  have hInt11 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12682717946928007762398216802039460718007497568081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97273974556494840683401 : Int) * (97273974556494840683401 : Int) * (12682717946928007762398216802039460718007497568081 : Int) = (9462226126017605637229089918391860768716926801 : Int) * 3561280380274488828976009 * 3561280380274488828976009 := rfl
  have hBridge15 : (q11EdgeS003G000082E0LogP1 * (q11EdgeS003G000082E0LogY ^ 2)) = N3.frac (9462226126017605637229089918391860768716926801) (12682717946928007762398216802039460718007497568081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12682717946928007762398216802039460718007497568081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12682717946928007762398216802039460718007497568081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9462226126017605637229089918391860768716926801 : Int) * 12682717946928007762398216802039460718007497568081 = (9462226126017605637229089918391860768716926801 : Int) * 12682717946928007762398216802039460718007497568081 := rfl
  have hBridge19 : (q11EdgeS003G000082E0LogP1 * (q11EdgeS003G000082E0LogY ^ 2)) = q11EdgeS003G000082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E0LogY ^ 2) 1 q11EdgeS003G000082E0LogP1 q11EdgeS003G000082E0LogP2 q11EdgeS003G000082E0LogP1_exact hBridge19
theorem q11EdgeS003G000082E0LogP3_exact : (q11EdgeS003G000082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082E0LogP3 := by
  have hBridge1 : q11EdgeS003G000082E0LogP3 = N3.frac (920428343430037314806558007784770133796879246108696400616123332730201) (45166714592949859714201753155828322368273054547084228069377183592993168729) := rfl
  have hBridge2 : q11EdgeS003G000082E0LogP2 = N3.frac (9462226126017605637229089918391860768716926801) (12682717946928007762398216802039460718007497568081) := rfl
  have hBridge3 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt4 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge8 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge10 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge9.trans hBridge8
  have hInt11 : (12682717946928007762398216802039460718007497568081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45166714592949859714201753155828322368273054547084228069377183592993168729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9462226126017605637229089918391860768716926801 : Int) * (97273974556494840683401 : Int) * (45166714592949859714201753155828322368273054547084228069377183592993168729 : Int) = (920428343430037314806558007784770133796879246108696400616123332730201 : Int) * 12682717946928007762398216802039460718007497568081 * 3561280380274488828976009 := rfl
  have hBridge15 : (q11EdgeS003G000082E0LogP2 * (q11EdgeS003G000082E0LogY ^ 2)) = N3.frac (920428343430037314806558007784770133796879246108696400616123332730201) (45166714592949859714201753155828322368273054547084228069377183592993168729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45166714592949859714201753155828322368273054547084228069377183592993168729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45166714592949859714201753155828322368273054547084228069377183592993168729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (920428343430037314806558007784770133796879246108696400616123332730201 : Int) * 45166714592949859714201753155828322368273054547084228069377183592993168729 = (920428343430037314806558007784770133796879246108696400616123332730201 : Int) * 45166714592949859714201753155828322368273054547084228069377183592993168729 := rfl
  have hBridge19 : (q11EdgeS003G000082E0LogP2 * (q11EdgeS003G000082E0LogY ^ 2)) = q11EdgeS003G000082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E0LogY ^ 2) 2 q11EdgeS003G000082E0LogP2 q11EdgeS003G000082E0LogP3 q11EdgeS003G000082E0LogP2_exact hBridge19
theorem q11EdgeS003G000082E0LogP4_exact : (q11EdgeS003G000082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082E0LogP4 := by
  have hBridge1 : q11EdgeS003G000082E0LogP4 = N3.frac (89533723259890144917108255704483588059955112189309537616927064788165605434193270373992093601) (160851334521329780321251534874320540907532920113141147843863279024877653436763516497843129230022561) := rfl
  have hBridge2 : q11EdgeS003G000082E0LogP3 = N3.frac (920428343430037314806558007784770133796879246108696400616123332730201) (45166714592949859714201753155828322368273054547084228069377183592993168729) := rfl
  have hBridge3 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt4 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge8 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge10 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge9.trans hBridge8
  have hInt11 : (45166714592949859714201753155828322368273054547084228069377183592993168729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (160851334521329780321251534874320540907532920113141147843863279024877653436763516497843129230022561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (920428343430037314806558007784770133796879246108696400616123332730201 : Int) * (97273974556494840683401 : Int) * (160851334521329780321251534874320540907532920113141147843863279024877653436763516497843129230022561 : Int) = (89533723259890144917108255704483588059955112189309537616927064788165605434193270373992093601 : Int) * 45166714592949859714201753155828322368273054547084228069377183592993168729 * 3561280380274488828976009 := rfl
  have hBridge15 : (q11EdgeS003G000082E0LogP3 * (q11EdgeS003G000082E0LogY ^ 2)) = N3.frac (89533723259890144917108255704483588059955112189309537616927064788165605434193270373992093601) (160851334521329780321251534874320540907532920113141147843863279024877653436763516497843129230022561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (160851334521329780321251534874320540907532920113141147843863279024877653436763516497843129230022561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (160851334521329780321251534874320540907532920113141147843863279024877653436763516497843129230022561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89533723259890144917108255704483588059955112189309537616927064788165605434193270373992093601 : Int) * 160851334521329780321251534874320540907532920113141147843863279024877653436763516497843129230022561 = (89533723259890144917108255704483588059955112189309537616927064788165605434193270373992093601 : Int) * 160851334521329780321251534874320540907532920113141147843863279024877653436763516497843129230022561 := rfl
  have hBridge19 : (q11EdgeS003G000082E0LogP3 * (q11EdgeS003G000082E0LogY ^ 2)) = q11EdgeS003G000082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E0LogY ^ 2) 3 q11EdgeS003G000082E0LogP3 q11EdgeS003G000082E0LogP4 q11EdgeS003G000082E0LogP3_exact hBridge19
theorem q11EdgeS003G000082E0LogP5_exact : (q11EdgeS003G000082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082E0LogP5 := by
  have hBridge1 : q11EdgeS003G000082E0LogP5 = N3.frac (8709301118330804260827301243338445175813164701020398168834229731992472138605400386236354634333825830610089599017001) (572836701771780332619771290749509863027402144474222434410923637890705856102502287036614251854497601490397989899113597739049) := rfl
  have hBridge2 : q11EdgeS003G000082E0LogP4 = N3.frac (89533723259890144917108255704483588059955112189309537616927064788165605434193270373992093601) (160851334521329780321251534874320540907532920113141147843863279024877653436763516497843129230022561) := rfl
  have hBridge3 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt4 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge8 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge10 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge9.trans hBridge8
  have hInt11 : (160851334521329780321251534874320540907532920113141147843863279024877653436763516497843129230022561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (572836701771780332619771290749509863027402144474222434410923637890705856102502287036614251854497601490397989899113597739049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89533723259890144917108255704483588059955112189309537616927064788165605434193270373992093601 : Int) * (97273974556494840683401 : Int) * (572836701771780332619771290749509863027402144474222434410923637890705856102502287036614251854497601490397989899113597739049 : Int) = (8709301118330804260827301243338445175813164701020398168834229731992472138605400386236354634333825830610089599017001 : Int) * 160851334521329780321251534874320540907532920113141147843863279024877653436763516497843129230022561 * 3561280380274488828976009 := rfl
  have hBridge15 : (q11EdgeS003G000082E0LogP4 * (q11EdgeS003G000082E0LogY ^ 2)) = N3.frac (8709301118330804260827301243338445175813164701020398168834229731992472138605400386236354634333825830610089599017001) (572836701771780332619771290749509863027402144474222434410923637890705856102502287036614251854497601490397989899113597739049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (572836701771780332619771290749509863027402144474222434410923637890705856102502287036614251854497601490397989899113597739049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (572836701771780332619771290749509863027402144474222434410923637890705856102502287036614251854497601490397989899113597739049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8709301118330804260827301243338445175813164701020398168834229731992472138605400386236354634333825830610089599017001 : Int) * 572836701771780332619771290749509863027402144474222434410923637890705856102502287036614251854497601490397989899113597739049 = (8709301118330804260827301243338445175813164701020398168834229731992472138605400386236354634333825830610089599017001 : Int) * 572836701771780332619771290749509863027402144474222434410923637890705856102502287036614251854497601490397989899113597739049 := rfl
  have hBridge19 : (q11EdgeS003G000082E0LogP4 * (q11EdgeS003G000082E0LogY ^ 2)) = q11EdgeS003G000082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E0LogY ^ 2) 4 q11EdgeS003G000082E0LogP4 q11EdgeS003G000082E0LogP5 q11EdgeS003G000082E0LogP4_exact hBridge19
theorem q11EdgeS003G000082E0LogP6_exact : (q11EdgeS003G000082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082E0LogP6 := by
  have hBridge1 : q11EdgeS003G000082E0LogP6 = N3.frac (847188335389362715376071197403468824929542822946431716728715358803601493214301210481402681624575684938466165444050001087369970832657500401) (2040032107120989811692480781267329711701745221075944289848386941157298013438032075157005109302547916692769832319318182053292944964318973260263475441) := rfl
  have hBridge2 : q11EdgeS003G000082E0LogP5 = N3.frac (8709301118330804260827301243338445175813164701020398168834229731992472138605400386236354634333825830610089599017001) (572836701771780332619771290749509863027402144474222434410923637890705856102502287036614251854497601490397989899113597739049) := rfl
  have hBridge3 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hInt4 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge8 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge10 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge9.trans hBridge8
  have hInt11 : (572836701771780332619771290749509863027402144474222434410923637890705856102502287036614251854497601490397989899113597739049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2040032107120989811692480781267329711701745221075944289848386941157298013438032075157005109302547916692769832319318182053292944964318973260263475441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8709301118330804260827301243338445175813164701020398168834229731992472138605400386236354634333825830610089599017001 : Int) * (97273974556494840683401 : Int) * (2040032107120989811692480781267329711701745221075944289848386941157298013438032075157005109302547916692769832319318182053292944964318973260263475441 : Int) = (847188335389362715376071197403468824929542822946431716728715358803601493214301210481402681624575684938466165444050001087369970832657500401 : Int) * 572836701771780332619771290749509863027402144474222434410923637890705856102502287036614251854497601490397989899113597739049 * 3561280380274488828976009 := rfl
  have hBridge15 : (q11EdgeS003G000082E0LogP5 * (q11EdgeS003G000082E0LogY ^ 2)) = N3.frac (847188335389362715376071197403468824929542822946431716728715358803601493214301210481402681624575684938466165444050001087369970832657500401) (2040032107120989811692480781267329711701745221075944289848386941157298013438032075157005109302547916692769832319318182053292944964318973260263475441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2040032107120989811692480781267329711701745221075944289848386941157298013438032075157005109302547916692769832319318182053292944964318973260263475441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2040032107120989811692480781267329711701745221075944289848386941157298013438032075157005109302547916692769832319318182053292944964318973260263475441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (847188335389362715376071197403468824929542822946431716728715358803601493214301210481402681624575684938466165444050001087369970832657500401 : Int) * 2040032107120989811692480781267329711701745221075944289848386941157298013438032075157005109302547916692769832319318182053292944964318973260263475441 = (847188335389362715376071197403468824929542822946431716728715358803601493214301210481402681624575684938466165444050001087369970832657500401 : Int) * 2040032107120989811692480781267329711701745221075944289848386941157298013438032075157005109302547916692769832319318182053292944964318973260263475441 := rfl
  have hBridge19 : (q11EdgeS003G000082E0LogP5 * (q11EdgeS003G000082E0LogY ^ 2)) = q11EdgeS003G000082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E0LogY ^ 2) 5 q11EdgeS003G000082E0LogP5 q11EdgeS003G000082E0LogP6 q11EdgeS003G000082E0LogP5_exact hBridge19
def q11EdgeS003G000082E0LogPositive : QI := ⟨((1919572267999 : Rat) / 1099511627776), ((1919572268311 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082E0LogPositive_exact : logPos q11EdgeS003G000082E0LogArgument q11EdgeS003G000082E0LogK = q11EdgeS003G000082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082E0LogArgument q11EdgeS003G000082E0LogK q11EdgeS003G000082E0LogDown q11EdgeS003G000082E0LogUp q11EdgeS003G000082E0LogY q11EdgeS003G000082E0LogH0 q11EdgeS003G000082E0LogP6 q11EdgeS003G000082E0LogPositive
    q11EdgeS003G000082E0LogDown_exact q11EdgeS003G000082E0LogUp_exact q11EdgeS003G000082E0LogY_exact q11EdgeS003G000082E0LogH0_exact q11EdgeS003G000082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082E0LogDown = N3.frac (787623868227) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082E0LogUp = N3.frac (196905967057) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G000082E0LogY = N3.frac (-311887759549) (1887135496003) := rfl
  have hBridge7 : q11EdgeS003G000082E0LogH0 = N3.frac (2003253127421655355804605018812147924078044073560646669383694884563080255333806871216049490788529980385191388432521073278030412) (1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785) := rfl
  have hBridge8 : q11EdgeS003G000082E0LogP6 = N3.frac (847188335389362715376071197403468824929542822946431716728715358803601493214301210481402681624575684938466165444050001087369970832657500401) (2040032107120989811692480781267329711701745221075944289848386941157298013438032075157005109302547916692769832319318182053292944964318973260263475441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (787623868227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 787623868226 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1887135496003 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887135496002 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-311887759549 : Int) * 1 < (0 : Int) * 1887135496003 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311887759548 rfl
  have hBridge16 : q11EdgeS003G000082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G000082E0LogY) = N3.frac (311887759549) (1887135496003) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-311887759549) (1887135496003))
  have hInt18 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-311887759549 : Int) * (2003253127421655355804605018812147924078044073560646669383694884563080255333806871216049490788529980385191388432521073278030412 : Int) * (3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355 : Int) = (-624790129721067503946734691534201813345072517524907436689689530177791286598339882180635252812736928929554258155787592514413758362165404188 : Int) * 1887135496003 * 1984879171639218852527507522447051675389948430603180735233850405291295791395170424581868382675834189164229035000428616165804785 := rfl
  have hBridge22 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogH0) = N3.frac (-624790129721067503946734691534201813345072517524907436689689530177791286598339882180635252812736928929554258155787592514413758362165404188) (3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-624790129721067503946734691534201813345072517524907436689689530177791286598339882180635252812736928929554258155787592514413758362165404188 : Int) * (3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355 : Int) = (-1249580259442135007893469383068403626690145035049814873379379060355582573196679764361270505625473857859108516311575185028827516724330808376 : Int) * 1 * 3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogH0)) = N3.frac (-1249580259442135007893469383068403626690145035049814873379379060355582573196679764361270505625473857859108516311575185028827516724330808376) (3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2040032107120989811692480781267329711701745221075944289848386941157298013438032075157005109302547916692769832319318182053292944964318973260263475441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3849817002333814336620599288062467206431611960975887016754631287870345561432667219455638211043668992159684520877831657367917234674700666740611007736816144162323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (311887759549 : Int) * (847188335389362715376071197403468824929542822946431716728715358803601493214301210481402681624575684938466165444050001087369970832657500401 : Int) * (3849817002333814336620599288062467206431611960975887016754631287870345561432667219455638211043668992159684520877831657367917234674700666740611007736816144162323 : Int) = (264227671840635125865557818724077598008142828829615374974632856690200922830839331062683358102769461913240316268885919551870834003859025801738459079149 : Int) * 1887135496003 * 2040032107120989811692480781267329711701745221075944289848386941157298013438032075157005109302547916692769832319318182053292944964318973260263475441 := rfl
  have hBridge32 : ((-q11EdgeS003G000082E0LogY) * q11EdgeS003G000082E0LogP6) = N3.frac (264227671840635125865557818724077598008142828829615374974632856690200922830839331062683358102769461913240316268885919551870834003859025801738459079149) (3849817002333814336620599288062467206431611960975887016754631287870345561432667219455638211043668992159684520877831657367917234674700666740611007736816144162323) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1887135496003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-311887759549 : Int) * (-311887759549 : Int) * (3561280380274488828976009 : Int) = (97273974556494840683401 : Int) * 1887135496003 * 1887135496003 := rfl
  have hBridge37 : (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) = N3.frac (97273974556494840683401) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G000082E0LogY ^ 2) = (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogY) := pow_two q11EdgeS003G000082E0LogY
  have hBridge39 : (q11EdgeS003G000082E0LogY ^ 2) = N3.frac (97273974556494840683401) (3561280380274488828976009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3561280380274488828976009 - (97273974556494840683401 : Int) * 1) * (3561280380274488828976009 : Int) = (3464006405717993988292608 : Int) * 1 * 3561280380274488828976009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G000082E0LogY ^ 2)) = N3.frac (3464006405717993988292608) (3561280380274488828976009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3849817002333814336620599288062467206431611960975887016754631287870345561432667219455638211043668992159684520877831657367917234674700666740611007736816144162323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3561280380274488828976009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3744661844316372087861104271545514248724730427623589647267702727440031409844990604087909650054855865688750616896859778793302279885671970688407439270826135781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3464006405717993988292608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (264227671840635125865557818724077598008142828829615374974632856690200922830839331062683358102769461913240316268885919551870834003859025801738459079149 : Int) * 3561280380274488828976009 * (3744661844316372087861104271545514248724730427623589647267702727440031409844990604087909650054855865688750616896859778793302279885671970688407439270826135781376 : Int) = (264227671840635125865557818724077598008142828829615374974632856690200922830839331062683358102769461913240316268885919551870834003859025801738459079149 : Int) * 3849817002333814336620599288062467206431611960975887016754631287870345561432667219455638211043668992159684520877831657367917234674700666740611007736816144162323 * (3464006405717993988292608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G000082E0LogY) * q11EdgeS003G000082E0LogP6) / ((1 : Rat) - (q11EdgeS003G000082E0LogY ^ 2))) = N3.frac (264227671840635125865557818724077598008142828829615374974632856690200922830839331062683358102769461913240316268885919551870834003859025801738459079149) (3744661844316372087861104271545514248724730427623589647267702727440031409844990604087909650054855865688750616896859778793302279885671970688407439270826135781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3744661844316372087861104271545514248724730427623589647267702727440031409844990604087909650054855865688750616896859778793302279885671970688407439270826135781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1872330922158186043930552135772757124362365213811794823633851363720015704922495302043954825027427932844375308448429889396651139942835985344203719635413067890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (264227671840635125865557818724077598008142828829615374974632856690200922830839331062683358102769461913240316268885919551870834003859025801738459079149 : Int) * (1872330922158186043930552135772757124362365213811794823633851363720015704922495302043954825027427932844375308448429889396651139942835985344203719635413067890688 : Int) = (264227671840635125865557818724077598008142828829615374974632856690200922830839331062683358102769461913240316268885919551870834003859025801738459079149 : Int) * 1 * 3744661844316372087861104271545514248724730427623589647267702727440031409844990604087909650054855865688750616896859778793302279885671970688407439270826135781376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G000082E0LogY) * q11EdgeS003G000082E0LogP6) / ((1 : Rat) - (q11EdgeS003G000082E0LogY ^ 2)))) = N3.frac (264227671840635125865557818724077598008142828829615374974632856690200922830839331062683358102769461913240316268885919551870834003859025801738459079149) (1872330922158186043930552135772757124362365213811794823633851363720015704922495302043954825027427932844375308448429889396651139942835985344203719635413067890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G000082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G000082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G000082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G000082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((196905967057 : Int) * 1099511627776 - (787623868227 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G000082E0LogUp - q11EdgeS003G000082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (787623868227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (787623868227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (787623868227 : Int) = (1 : Int) * 1099511627776 * (787623868227 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G000082E0LogUp - q11EdgeS003G000082E0LogDown) / q11EdgeS003G000082E0LogDown) = N3.frac (1) (787623868227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1872330922158186043930552135772757124362365213811794823633851363720015704922495302043954825027427932844375308448429889396651139942835985344203719635413067890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (44133514593728671035505871771786417931398608611278020842797925001971798758887389262464649447075086988474560841998704535778205441509705368827659105691879457423360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1249580259442135007893469383068403626690145035049814873379379060355582573196679764361270505625473857859108516311575185028827516724330808376 : Int) * 1872330922158186043930552135772757124362365213811794823633851363720015704922495302043954825027427932844375308448429889396651139942835985344203719635413067890688 - (264227671840635125865557818724077598008142828829615374974632856690200922830839331062683358102769461913240316268885919551870834003859025801738459079149 : Int) * 3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355) * (44133514593728671035505871771786417931398608611278020842797925001971798758887389262464649447075086988474560841998704535778205441509705368827659105691879457423360 : Int) = (-14722972874140837667489371676786912250451102693706591638272224240081826350003276195865172270881661911589241186585591594129411539011478145027172900805675354026487 : Int) * 3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355 * 1872330922158186043930552135772757124362365213811794823633851363720015704922495302043954825027427932844375308448429889396651139942835985344203719635413067890688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082E0LogY) * q11EdgeS003G000082E0LogP6) / ((1 : Rat) - (q11EdgeS003G000082E0LogY ^ 2))))) = N3.frac (-14722972874140837667489371676786912250451102693706591638272224240081826350003276195865172270881661911589241186585591594129411539011478145027172900805675354026487) (44133514593728671035505871771786417931398608611278020842797925001971798758887389262464649447075086988474560841998704535778205441509705368827659105691879457423360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G000082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (44133514593728671035505871771786417931398608611278020842797925001971798758887389262464649447075086988474560841998704535778205441509705368827659105691879457423360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4208899936077944854307734658411638062610493527534296116142075061986141086472262312170472092349537562224823078346128896310635131979914223559156332558811136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-14722972874140837667489371676786912250451102693706591638272224240081826350003276195865172270881661911589241186585591594129411539011478145027172900805675354026487 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 44133514593728671035505871771786417931398608611278020842797925001971798758887389262464649447075086988474560841998704535778205441509705368827659105691879457423360) * (4208899936077944854307734658411638062610493527534296116142075061986141086472262312170472092349537562224823078346128896310635131979914223559156332558811136000000000000000000000 : Int) = (7348069262732682020880852723268584126569733595761475594181408596488808783669622687541346535548646940933127833338225106646792894622450760895492339096011951815187453873440568761 : Int) * 44133514593728671035505871771786417931398608611278020842797925001971798758887389262464649447075086988474560841998704535778205441509705368827659105691879457423360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082E0LogY) * q11EdgeS003G000082E0LogP6) / ((1 : Rat) - (q11EdgeS003G000082E0LogY ^ 2))))) + ((q11EdgeS003G000082E0LogK : Rat) * L2.lo)) = N3.frac (7348069262732682020880852723268584126569733595761475594181408596488808783669622687541346535548646940933127833338225106646792894622450760895492339096011951815187453873440568761) (4208899936077944854307734658411638062610493527534296116142075061986141086472262312170472092349537562224823078346128896310635131979914223559156332558811136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1872330922158186043930552135772757124362365213811794823633851363720015704922495302043954825027427932844375308448429889396651139942835985344203719635413067890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (308934602156100697248541102402504925519790260278946145899585475013802591312211724837252546129525608919321925893990931750447438090567937581793613739843156201963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1249580259442135007893469383068403626690145035049814873379379060355582573196679764361270505625473857859108516311575185028827516724330808376 : Int) * 1872330922158186043930552135772757124362365213811794823633851363720015704922495302043954825027427932844375308448429889396651139942835985344203719635413067890688 + (264227671840635125865557818724077598008142828829615374974632856690200922830839331062683358102769461913240316268885919551870834003859025801738459079149 : Int) * 3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355) * (308934602156100697248541102402504925519790260278946145899585475013802591312211724837252546129525608919321925893990931750447438090567937581793613739843156201963520 : Int) = (-103060810031790731965016010201874305574212111513259007954132495938943941742256628836879226645486125207210765874729836790173527320962971793916731791066035982066239 : Int) * 3745735940077401039831966418574430519741982480026924901254986502784892058993111358572020294221423764930222687990627903885650917028645774355 * 1872330922158186043930552135772757124362365213811794823633851363720015704922495302043954825027427932844375308448429889396651139942835985344203719635413067890688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082E0LogY) * q11EdgeS003G000082E0LogP6) / ((1 : Rat) - (q11EdgeS003G000082E0LogY ^ 2))))) = N3.frac (-103060810031790731965016010201874305574212111513259007954132495938943941742256628836879226645486125207210765874729836790173527320962971793916731791066035982066239) (308934602156100697248541102402504925519790260278946145899585475013802591312211724837252546129525608919321925893990931750447438090567937581793613739843156201963520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (308934602156100697248541102402504925519790260278946145899585475013802591312211724837252546129525608919321925893990931750447438090567937581793613739843156201963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (787623868227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (308934602156100697248541102402504925519790260278946145899585475013802591312211724837252546129525608919321925893990931750447438090567937581793613739843156201963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-103060810031790731965016010201874305574212111513259007954132495938943941742256628836879226645486125207210765874729836790173527320962971793916731791066035982066239 : Int) * 787623868227 + (1 : Int) * 308934602156100697248541102402504925519790260278946145899585475013802591312211724837252546129525608919321925893990931750447438090567937581793613739843156201963520) * (308934602156100697248541102402504925519790260278946145899585475013802591312211724837252546129525608919321925893990931750447438090567937581793613739843156201963520 : Int) = (-103060810031398495753521384600661238868459183793051986919833479024040458097026731101168372160778091222008070247077387311056313849226434754378496226058229310972479 : Int) * 308934602156100697248541102402504925519790260278946145899585475013802591312211724837252546129525608919321925893990931750447438090567937581793613739843156201963520 * 787623868227 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082E0LogY) * q11EdgeS003G000082E0LogP6) / ((1 : Rat) - (q11EdgeS003G000082E0LogY ^ 2))))) + ((q11EdgeS003G000082E0LogUp - q11EdgeS003G000082E0LogDown) / q11EdgeS003G000082E0LogDown)) = N3.frac (-103060810031398495753521384600661238868459183793051986919833479024040458097026731101168372160778091222008070247077387311056313849226434754378496226058229310972479) (308934602156100697248541102402504925519790260278946145899585475013802591312211724837252546129525608919321925893990931750447438090567937581793613739843156201963520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G000082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (308934602156100697248541102402504925519790260278946145899585475013802591312211724837252546129525608919321925893990931750447438090567937581793613739843156201963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29462299552545613980154142608881466438273454692740072812994525433902987605305836185193304646446762935573761548422902274174445923859399564914094327911677952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-103060810031398495753521384600661238868459183793051986919833479024040458097026731101168372160778091222008070247077387311056313849226434754378496226058229310972479 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 308934602156100697248541102402504925519790260278946145899585475013802591312211724837252546129525608919321925893990931750447438090567937581793613739843156201963520) * (29462299552545613980154142608881466438273454692740072812994525433902987605305836185193304646446762935573761548422902274174445923859399564914094327911677952000000000000000000000 : Int) = (51436484847481756468842725057993027669294653569578611527417849585571156113706210922214898152302955471529107786688110516978860677771573075297897400002383228971257287551432296433 : Int) * 308934602156100697248541102402504925519790260278946145899585475013802591312211724837252546129525608919321925893990931750447438090567937581793613739843156201963520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082E0LogY) * q11EdgeS003G000082E0LogP6) / ((1 : Rat) - (q11EdgeS003G000082E0LogY ^ 2))))) + ((q11EdgeS003G000082E0LogUp - q11EdgeS003G000082E0LogDown) / q11EdgeS003G000082E0LogDown)) + ((q11EdgeS003G000082E0LogK : Rat) * L2.hi)) = N3.frac (51436484847481756468842725057993027669294653569578611527417849585571156113706210922214898152302955471529107786688110516978860677771573075297897400002383228971257287551432296433) (29462299552545613980154142608881466438273454692740072812994525433902987605305836185193304646446762935573761548422902274174445923859399564914094327911677952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4208899936077944854307734658411638062610493527534296116142075061986141086472262312170472092349537562224823078346128896310635131979914223559156332558811136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1919572267999 : Int) * 4208899936077944854307734658411638062610493527534296116142075061986141086472262312170472092349537562224823078346128896310635131979914223559156332558811136000000000000000000000 ≤ (7348069262732682020880852723268584126569733595761475594181408596488808783669622687541346535548646940933127833338225106646792894622450760895492339096011951815187453873440568761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16693906565755776837785465543573864654854871197219315134349034234943204800909974054252280961083559408415538929868737429031635683709947473686107649998462959556052002365505536 rfl
  have hInt115 : (7348069262732682020880852723268584126569733595761475594181408596488808783669622687541346535548646940933127833338225106646792894622450760895492339096011951815187453873440568761 : Int) * 1099511627776 < ((1919572267999 : Int)+1) * 4208899936077944854307734658411638062610493527534296116142075061986141086472262312170472092349537562224823078346128896310635131979914223559156332558811136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192206029512189077469949192868064197955638656337076801007726027751197881671352338116219811388454002816407539416260158881603496296204276085470224908812673040443947997634494463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082E0LogY) * q11EdgeS003G000082E0LogP6) / ((1 : Rat) - (q11EdgeS003G000082E0LogY ^ 2))))) + ((q11EdgeS003G000082E0LogK : Rat) * L2.lo))) = N3.frac (1919572267999) 1099511627776 := root129_rdn_cert (1919572267999 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29462299552545613980154142608881466438273454692740072812994525433902987605305836185193304646446762935573761548422902274174445923859399564914094327911677952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1919572268311 : Int)-1) * 29462299552545613980154142608881466438273454692740072812994525433902987605305836185193304646446762935573761548422902274174445923859399564914094327911677952000000000000000000000 < (51436484847481756468842725057993027669294653569578611527417849585571156113706210922214898152302955471529107786688110516978860677771573075297897400002383228971257287551432296433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21542886894747604275720169489059935458312376030693821179723967252591158032903750712002023700455079481192556958713294898319759984150247068133978706694721032977825571305588523007 rfl
  have hInt119 : (51436484847481756468842725057993027669294653569578611527417849585571156113706210922214898152302955471529107786688110516978860677771573075297897400002383228971257287551432296433 : Int) * 1099511627776 ≤ (1919572268311 : Int) * 29462299552545613980154142608881466438273454692740072812994525433902987605305836185193304646446762935573761548422902274174445923859399564914094327911677952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7919412657798009704433973119821530979961078662046251633270558181311829572402085473191280945991683454381204589709607375854685939709152496780115621216956919022174428694411476992 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082E0LogY) * q11EdgeS003G000082E0LogP6) / ((1 : Rat) - (q11EdgeS003G000082E0LogY ^ 2))))) + ((q11EdgeS003G000082E0LogUp - q11EdgeS003G000082E0LogDown) / q11EdgeS003G000082E0LogDown)) + ((q11EdgeS003G000082E0LogK : Rat) * L2.hi))) = N3.frac (1919572268311) 1099511627776 := root129_rup_cert (1919572268311 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G000082E0LogPositive.lo = N3.frac (1919572267999) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G000082E0LogPositive.hi = N3.frac (1919572268311) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1919572267999 : Int) * 1099511627776 = (1919572267999 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082E0LogY) * q11EdgeS003G000082E0LogP6) / ((1 : Rat) - (q11EdgeS003G000082E0LogY ^ 2))))) + ((q11EdgeS003G000082E0LogK : Rat) * L2.lo))) = q11EdgeS003G000082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1919572268311 : Int) * 1099511627776 = (1919572268311 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G000082E0LogY * q11EdgeS003G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082E0LogY) * q11EdgeS003G000082E0LogP6) / ((1 : Rat) - (q11EdgeS003G000082E0LogY ^ 2))))) + ((q11EdgeS003G000082E0LogUp - q11EdgeS003G000082E0LogDown) / q11EdgeS003G000082E0LogDown)) + ((q11EdgeS003G000082E0LogK : Rat) * L2.hi))) = q11EdgeS003G000082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G000082E0LogValue : QI := ⟨((1919572267999 : Rat) / 1099511627776), ((1919572268311 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082E0LogValue_exact : logI q11EdgeS003G000082E0LogArgument = q11EdgeS003G000082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082E0LogArgument q11EdgeS003G000082E0LogK q11EdgeS003G000082E0LogPositive q11EdgeS003G000082E0LogValue q11EdgeS003G000082E0LogK_exact q11EdgeS003G000082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082E0LogArgument = N3.frac (145740083939874741250555101786597551645178401) (25431383460590469848806464288075360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt7 : (0 : Int) * 25431383460590469848806464288075360025000000 < (145740083939874741250555101786597551645178401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145740083939874741250555101786597551645178400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082E0LogPositive.lo = N3.frac (1919572267999) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G000082E0LogPositive.hi = N3.frac (1919572268311) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G000082E0LogValue.lo = N3.frac (1919572267999) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G000082E0LogValue.hi = N3.frac (1919572268311) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1919572267999 : Int) * 1099511627776 = (1919572267999 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G000082E0LogPositive.lo = q11EdgeS003G000082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1919572268311 : Int) * 1099511627776 = (1919572268311 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G000082E0LogPositive.hi = q11EdgeS003G000082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082E0AtanMagnitude : Rat := ((12025548332811750012049 : Rat) / 1061259268550000000000)
def q11EdgeS003G000082E0AtanReduced : Rat := ((1061259268550000000000 : Rat) / 12025548332811750012049)
def q11EdgeS003G000082E0AtanRatio : Rat := ((1061259268550000000000 : Rat) / 12025548332811750012049)
def q11EdgeS003G000082E0AtanDown : Rat := ((97032324311 : Rat) / 1099511627776)
def q11EdgeS003G000082E0AtanUp : Rat := ((12129040539 : Rat) / 137438953472)
def q11EdgeS003G000082E0AtanIndex : Nat := 0
theorem q11EdgeS003G000082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082E0AtanArgument = q11EdgeS003G000082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082E0AtanArgument = N3.frac (12025548332811750012049) (1061259268550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (0 : Int) * 1061259268550000000000 ≤ (12025548332811750012049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12025548332811750012049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082E0AtanMagnitude = N3.frac (12025548332811750012049) (1061259268550000000000) := rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12025548332811750012049 : Int) * 1061259268550000000000 = (12025548332811750012049 : Int) * 1061259268550000000000 := rfl
  have hBridge11 : q11EdgeS003G000082E0AtanArgument = q11EdgeS003G000082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082E0AtanMagnitude = q11EdgeS003G000082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G000082E0AtanMagnitude = N3.frac (12025548332811750012049) (1061259268550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (1 : Int) * 1061259268550000000000 < (12025548332811750012049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10964289064261750012048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12025548332811750012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12025548332811750012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1061259268550000000000 * (12025548332811750012049 : Int) = (1061259268550000000000 : Int) * 1 * (12025548332811750012049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082E0AtanMagnitude) = N3.frac (1061259268550000000000) (12025548332811750012049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082E0AtanReduced = N3.frac (1061259268550000000000) (12025548332811750012049) := rfl
  have hInt14 : (12025548332811750012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12025548332811750012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1061259268550000000000 : Int) * 12025548332811750012049 = (1061259268550000000000 : Int) * 12025548332811750012049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082E0AtanMagnitude) = q11EdgeS003G000082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082E0AtanIndex_exact : atIdx q11EdgeS003G000082E0AtanReduced = q11EdgeS003G000082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G000082E0AtanReduced = N3.frac (1061259268550000000000) (12025548332811750012049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12025548332811750012049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12025548332811750012048 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1061259268550000000000 : Int) * 8 < (1 : Int) * 12025548332811750012049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3535474184411750012048 rfl
  have hBridge13 : q11EdgeS003G000082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G000082E0AtanIndex]
theorem q11EdgeS003G000082E0AtanRatio_exact : (q11EdgeS003G000082E0AtanReduced - (q11EdgeS003G000082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082E0AtanReduced * ((q11EdgeS003G000082E0AtanIndex : Rat) / 4)) = q11EdgeS003G000082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G000082E0AtanReduced = N3.frac (1061259268550000000000) (12025548332811750012049) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G000082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G000082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G000082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12025548332811750012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12025548332811750012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1061259268550000000000 : Int) * 1 - (0 : Int) * 12025548332811750012049) * (12025548332811750012049 : Int) = (1061259268550000000000 : Int) * 12025548332811750012049 * 1 := rfl
  have hBridge16 : (q11EdgeS003G000082E0AtanReduced - ((q11EdgeS003G000082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1061259268550000000000) (12025548332811750012049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12025548332811750012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061259268550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12025548332811750012049 * 1 := rfl
  have hBridge22 : (q11EdgeS003G000082E0AtanReduced * ((q11EdgeS003G000082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082E0AtanReduced * ((q11EdgeS003G000082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12025548332811750012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12025548332811750012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1061259268550000000000 : Int) * 1 * (12025548332811750012049 : Int) = (1061259268550000000000 : Int) * 12025548332811750012049 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082E0AtanReduced - ((q11EdgeS003G000082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082E0AtanReduced * ((q11EdgeS003G000082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1061259268550000000000) (12025548332811750012049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082E0AtanRatio = N3.frac (1061259268550000000000) (12025548332811750012049) := rfl
  have hInt35 : (12025548332811750012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12025548332811750012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1061259268550000000000 : Int) * 12025548332811750012049 = (1061259268550000000000 : Int) * 12025548332811750012049 := rfl
  have hBridge38 : ((q11EdgeS003G000082E0AtanReduced - ((q11EdgeS003G000082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082E0AtanReduced * ((q11EdgeS003G000082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082E0AtanDown_exact : rdn q11EdgeS003G000082E0AtanRatio = q11EdgeS003G000082E0AtanDown := by
  have hBridge1 : q11EdgeS003G000082E0AtanRatio = N3.frac (1061259268550000000000) (12025548332811750012049) := rfl
  have hInt2 : 0 < (12025548332811750012049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97032324311 : Int) * 12025548332811750012049 ≤ (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8782533564203274376761 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 < ((97032324311 : Int)+1) * 12025548332811750012049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3243014768608475635287 rfl
  have hBridge5 : (rdn q11EdgeS003G000082E0AtanRatio) = N3.frac (97032324311) 1099511627776 := root129_rdn_cert (97032324311 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97032324311 : Int) * 1099511627776 = (97032324311 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082E0AtanRatio) = q11EdgeS003G000082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082E0AtanUp_exact : rup q11EdgeS003G000082E0AtanRatio = q11EdgeS003G000082E0AtanUp := by
  have hBridge1 : q11EdgeS003G000082E0AtanRatio = N3.frac (1061259268550000000000) (12025548332811750012049) := rfl
  have hInt2 : 0 < (12025548332811750012049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97032324312 : Int)-1) * 12025548332811750012049 < (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8782533564203274376760 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 ≤ (97032324312 : Int) * 12025548332811750012049 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3243014768608475635288 rfl
  have hBridge5 : (rup q11EdgeS003G000082E0AtanRatio) = N3.frac (97032324312) 1099511627776 := root129_rup_cert (97032324312 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082E0AtanUp = N3.frac (12129040539) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97032324312 : Int) * 137438953472 = (12129040539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082E0AtanRatio) = q11EdgeS003G000082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082E0AtanH0 : Rat := ((8924375681249304115717164455037063558184608923801188053879983025466550273254393517341232361894559205599155098352863032706773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G000082E0AtanH1 : Rat := ((2455600477301507967542163989678208986537314518790705375147025119273283577054560992459516365854021627 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G000082E0AtanH2 : Rat := ((1217654597168745085272360237219927300721116592842983387292391428112290352693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G000082E0AtanH3 : Rat := ((143817804744875049792472839157258069789163037187615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G000082E0AtanH4 : Rat := ((13213446568110165187145447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G000082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082E0AtanP1 : Rat := ((9415271961195081624721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G000082E0AtanP2 : Rat := ((88647346103266278623721968336065785078327841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G000082E0AtanP3 : Rat := ((834638872200439071947773111813097164694612140427184794468168157361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G000082E0AtanP4 : Rat := ((7858351971152279073242894570568712600028157806509931013671158175735015752175620675721281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G000082E0AtanP5 : Rat := ((73988520975192154089712750116864967598007976049099013996304900139162400377092615407195398422248348376035387601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G000082E0AtanP6 : Rat := ((696622046988020865870608207474511150733685116851427922562931174005759025305537388609160962897145388361572997018418160834794058484321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G000082E0AtanH6_exact : hsum (-q11EdgeS003G000082E0AtanDown ^ 2) 6 0 = q11EdgeS003G000082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97032324311 : Int) * (97032324311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0AtanDown ^ 2) = (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) := pow_two q11EdgeS003G000082E0AtanDown
  have hBridge8 : (q11EdgeS003G000082E0AtanDown ^ 2) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E0AtanDown ^ 2)) = N3.frac (-9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082E0AtanH5_exact : hsum (-q11EdgeS003G000082E0AtanDown ^ 2) 5 1 = q11EdgeS003G000082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97032324311 : Int) * (97032324311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0AtanDown ^ 2) = (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) := pow_two q11EdgeS003G000082E0AtanDown
  have hBridge8 : (q11EdgeS003G000082E0AtanDown ^ 2) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E0AtanDown ^ 2)) = N3.frac (-9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9415271961195081624721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH6)) = q11EdgeS003G000082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082E0AtanDown ^ 2) 5 0 q11EdgeS003G000082E0AtanH6 q11EdgeS003G000082E0AtanH5 q11EdgeS003G000082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bdfae57aeab9742c : q11EdgeS003G000082E0AtanH4 = N3.frac (13213446568110165187145447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanH4_exact : hsum (-q11EdgeS003G000082E0AtanDown ^ 2) 4 2 = q11EdgeS003G000082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97032324311 : Int) * (97032324311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0AtanDown ^ 2) = (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) := pow_two q11EdgeS003G000082E0AtanDown
  have hBridge8 : (q11EdgeS003G000082E0AtanDown ^ 2) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E0AtanDown ^ 2)) = N3.frac (-9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E0AtanH4 = N3.frac (13213446568110165187145447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bdfae57aeab9742c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9415271961195081624721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9415271961195081624721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH5) = N3.frac (-9415271961195081624721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9415271961195081624721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13213446568110165187145447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH5)) = N3.frac (13213446568110165187145447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13213446568110165187145447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13213446568110165187145447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH5)) = q11EdgeS003G000082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082E0AtanDown ^ 2) 4 1 q11EdgeS003G000082E0AtanH5 q11EdgeS003G000082E0AtanH4 q11EdgeS003G000082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c86d77e4a65d0184 : q11EdgeS003G000082E0AtanH3 = N3.frac (143817804744875049792472839157258069789163037187615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanH3_exact : hsum (-q11EdgeS003G000082E0AtanDown ^ 2) 3 3 = q11EdgeS003G000082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97032324311 : Int) * (97032324311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0AtanDown ^ 2) = (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) := pow_two q11EdgeS003G000082E0AtanDown
  have hBridge8 : (q11EdgeS003G000082E0AtanDown ^ 2) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E0AtanDown ^ 2)) = N3.frac (-9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E0AtanH3 = N3.frac (143817804744875049792472839157258069789163037187615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c86d77e4a65d0184
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082E0AtanH4 = N3.frac (13213446568110165187145447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bdfae57aeab9742c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9415271961195081624721 : Int) * (13213446568110165187145447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-124408192983477015670279897379135593824897795287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH4) = N3.frac (-124408192983477015670279897379135593824897795287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-124408192983477015670279897379135593824897795287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143817804744875049792472839157258069789163037187615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH4)) = N3.frac (143817804744875049792472839157258069789163037187615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143817804744875049792472839157258069789163037187615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143817804744875049792472839157258069789163037187615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH4)) = q11EdgeS003G000082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082E0AtanDown ^ 2) 3 2 q11EdgeS003G000082E0AtanH4 q11EdgeS003G000082E0AtanH3 q11EdgeS003G000082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_828463c2683cd5e5 : q11EdgeS003G000082E0AtanH2 = N3.frac (1217654597168745085272360237219927300721116592842983387292391428112290352693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanH2_exact : hsum (-q11EdgeS003G000082E0AtanDown ^ 2) 2 4 = q11EdgeS003G000082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97032324311 : Int) * (97032324311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0AtanDown ^ 2) = (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) := pow_two q11EdgeS003G000082E0AtanDown
  have hBridge8 : (q11EdgeS003G000082E0AtanDown ^ 2) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E0AtanDown ^ 2)) = N3.frac (-9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E0AtanH2 = N3.frac (1217654597168745085272360237219927300721116592842983387292391428112290352693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_828463c2683cd5e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082E0AtanH3 = N3.frac (143817804744875049792472839157258069789163037187615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c86d77e4a65d0184
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9415271961195081624721 : Int) * (143817804744875049792472839157258069789163037187615 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1354083744535051025772986158983046149465949538364110137176333876699030415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH3) = N3.frac (-1354083744535051025772986158983046149465949538364110137176333876699030415) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1354083744535051025772986158983046149465949538364110137176333876699030415 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217654597168745085272360237219927300721116592842983387292391428112290352693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH3)) = N3.frac (1217654597168745085272360237219927300721116592842983387292391428112290352693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217654597168745085272360237219927300721116592842983387292391428112290352693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217654597168745085272360237219927300721116592842983387292391428112290352693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH3)) = q11EdgeS003G000082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082E0AtanDown ^ 2) 2 3 q11EdgeS003G000082E0AtanH3 q11EdgeS003G000082E0AtanH2 q11EdgeS003G000082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a27cf6c422955e6d : q11EdgeS003G000082E0AtanH1 = N3.frac (2455600477301507967542163989678208986537314518790705375147025119273283577054560992459516365854021627) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanH1_exact : hsum (-q11EdgeS003G000082E0AtanDown ^ 2) 1 5 = q11EdgeS003G000082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97032324311 : Int) * (97032324311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0AtanDown ^ 2) = (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) := pow_two q11EdgeS003G000082E0AtanDown
  have hBridge8 : (q11EdgeS003G000082E0AtanDown ^ 2) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E0AtanDown ^ 2)) = N3.frac (-9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E0AtanH1 = N3.frac (2455600477301507967542163989678208986537314518790705375147025119273283577054560992459516365854021627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a27cf6c422955e6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082E0AtanH2 = N3.frac (1217654597168745085272360237219927300721116592842983387292391428112290352693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_828463c2683cd5e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9415271961195081624721 : Int) * (1217654597168745085272360237219927300721116592842983387292391428112290352693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11464549187143177624086080947623705828809204531228574141807937761380206222078842817004844557723653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH2) = N3.frac (-11464549187143177624086080947623705828809204531228574141807937761380206222078842817004844557723653) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11464549187143177624086080947623705828809204531228574141807937761380206222078842817004844557723653 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455600477301507967542163989678208986537314518790705375147025119273283577054560992459516365854021627 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH2)) = N3.frac (2455600477301507967542163989678208986537314518790705375147025119273283577054560992459516365854021627) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455600477301507967542163989678208986537314518790705375147025119273283577054560992459516365854021627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455600477301507967542163989678208986537314518790705375147025119273283577054560992459516365854021627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH2)) = q11EdgeS003G000082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082E0AtanDown ^ 2) 1 4 q11EdgeS003G000082E0AtanH2 q11EdgeS003G000082E0AtanH1 q11EdgeS003G000082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_785918f4b8c666ff : q11EdgeS003G000082E0AtanH0 = N3.frac (8924375681249304115717164455037063558184608923801188053879983025466550273254393517341232361894559205599155098352863032706773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanH0_exact : hsum (-q11EdgeS003G000082E0AtanDown ^ 2) 0 6 = q11EdgeS003G000082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97032324311 : Int) * (97032324311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E0AtanDown ^ 2) = (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) := pow_two q11EdgeS003G000082E0AtanDown
  have hBridge8 : (q11EdgeS003G000082E0AtanDown ^ 2) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E0AtanDown ^ 2)) = N3.frac (-9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E0AtanH0 = N3.frac (8924375681249304115717164455037063558184608923801188053879983025466550273254393517341232361894559205599155098352863032706773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_785918f4b8c666ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082E0AtanH1 = N3.frac (2455600477301507967542163989678208986537314518790705375147025119273283577054560992459516365854021627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a27cf6c422955e6d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9415271961195081624721 : Int) * (2455600477301507967542163989678208986537314518790705375147025119273283577054560992459516365854021627 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-23120146321834147440595475953372586367821648352071418078251644946793737033961222050488787221118380326249392532707031841067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH1) = N3.frac (-23120146321834147440595475953372586367821648352071418078251644946793737033961222050488787221118380326249392532707031841067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-23120146321834147440595475953372586367821648352071418078251644946793737033961222050488787221118380326249392532707031841067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8924375681249304115717164455037063558184608923801188053879983025466550273254393517341232361894559205599155098352863032706773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH1)) = N3.frac (8924375681249304115717164455037063558184608923801188053879983025466550273254393517341232361894559205599155098352863032706773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8924375681249304115717164455037063558184608923801188053879983025466550273254393517341232361894559205599155098352863032706773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8924375681249304115717164455037063558184608923801188053879983025466550273254393517341232361894559205599155098352863032706773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082E0AtanDown ^ 2)) * q11EdgeS003G000082E0AtanH1)) = q11EdgeS003G000082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082E0AtanDown ^ 2) 0 5 q11EdgeS003G000082E0AtanH1 q11EdgeS003G000082E0AtanH0 q11EdgeS003G000082E0AtanH1_exact hBridge33
theorem q11EdgeS003G000082E0AtanP0_exact : (q11EdgeS003G000082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G000082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_030da99e1272d248 : q11EdgeS003G000082E0AtanP1 = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanP1_exact : (q11EdgeS003G000082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G000082E0AtanP1 = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_030da99e1272d248
  have hBridge2 : q11EdgeS003G000082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97032324311 : Int) * (97032324311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E0AtanDown ^ 2) = (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) := pow_two q11EdgeS003G000082E0AtanDown
  have hBridge10 : (q11EdgeS003G000082E0AtanDown ^ 2) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9415271961195081624721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E0AtanP0 * (q11EdgeS003G000082E0AtanDown ^ 2)) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9415271961195081624721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9415271961195081624721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082E0AtanP0 * (q11EdgeS003G000082E0AtanDown ^ 2)) = q11EdgeS003G000082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E0AtanDown ^ 2) 0 q11EdgeS003G000082E0AtanP0 q11EdgeS003G000082E0AtanP1 q11EdgeS003G000082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_51a9b19d5a7e0ba4 : q11EdgeS003G000082E0AtanP2 = N3.frac (88647346103266278623721968336065785078327841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanP2_exact : (q11EdgeS003G000082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G000082E0AtanP2 = N3.frac (88647346103266278623721968336065785078327841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51a9b19d5a7e0ba4
  have hBridge2 : q11EdgeS003G000082E0AtanP1 = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_030da99e1272d248
  have hBridge3 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97032324311 : Int) * (97032324311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E0AtanDown ^ 2) = (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) := pow_two q11EdgeS003G000082E0AtanDown
  have hBridge10 : (q11EdgeS003G000082E0AtanDown ^ 2) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9415271961195081624721 : Int) * (9415271961195081624721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (88647346103266278623721968336065785078327841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E0AtanP1 * (q11EdgeS003G000082E0AtanDown ^ 2)) = N3.frac (88647346103266278623721968336065785078327841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88647346103266278623721968336065785078327841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (88647346103266278623721968336065785078327841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082E0AtanP1 * (q11EdgeS003G000082E0AtanDown ^ 2)) = q11EdgeS003G000082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E0AtanDown ^ 2) 1 q11EdgeS003G000082E0AtanP1 q11EdgeS003G000082E0AtanP2 q11EdgeS003G000082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b0c0242803a2fe3b : q11EdgeS003G000082E0AtanP3 = N3.frac (834638872200439071947773111813097164694612140427184794468168157361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanP3_exact : (q11EdgeS003G000082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G000082E0AtanP3 = N3.frac (834638872200439071947773111813097164694612140427184794468168157361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b0c0242803a2fe3b
  have hBridge2 : q11EdgeS003G000082E0AtanP2 = N3.frac (88647346103266278623721968336065785078327841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51a9b19d5a7e0ba4
  have hBridge3 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97032324311 : Int) * (97032324311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E0AtanDown ^ 2) = (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) := pow_two q11EdgeS003G000082E0AtanDown
  have hBridge10 : (q11EdgeS003G000082E0AtanDown ^ 2) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88647346103266278623721968336065785078327841 : Int) * (9415271961195081624721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (834638872200439071947773111813097164694612140427184794468168157361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E0AtanP2 * (q11EdgeS003G000082E0AtanDown ^ 2)) = N3.frac (834638872200439071947773111813097164694612140427184794468168157361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (834638872200439071947773111813097164694612140427184794468168157361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (834638872200439071947773111813097164694612140427184794468168157361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082E0AtanP2 * (q11EdgeS003G000082E0AtanDown ^ 2)) = q11EdgeS003G000082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E0AtanDown ^ 2) 2 q11EdgeS003G000082E0AtanP2 q11EdgeS003G000082E0AtanP3 q11EdgeS003G000082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_376e441e1cd095d6 : q11EdgeS003G000082E0AtanP4 = N3.frac (7858351971152279073242894570568712600028157806509931013671158175735015752175620675721281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanP4_exact : (q11EdgeS003G000082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G000082E0AtanP4 = N3.frac (7858351971152279073242894570568712600028157806509931013671158175735015752175620675721281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_376e441e1cd095d6
  have hBridge2 : q11EdgeS003G000082E0AtanP3 = N3.frac (834638872200439071947773111813097164694612140427184794468168157361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b0c0242803a2fe3b
  have hBridge3 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97032324311 : Int) * (97032324311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E0AtanDown ^ 2) = (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) := pow_two q11EdgeS003G000082E0AtanDown
  have hBridge10 : (q11EdgeS003G000082E0AtanDown ^ 2) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (834638872200439071947773111813097164694612140427184794468168157361 : Int) * (9415271961195081624721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7858351971152279073242894570568712600028157806509931013671158175735015752175620675721281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E0AtanP3 * (q11EdgeS003G000082E0AtanDown ^ 2)) = N3.frac (7858351971152279073242894570568712600028157806509931013671158175735015752175620675721281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7858351971152279073242894570568712600028157806509931013671158175735015752175620675721281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7858351971152279073242894570568712600028157806509931013671158175735015752175620675721281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082E0AtanP3 * (q11EdgeS003G000082E0AtanDown ^ 2)) = q11EdgeS003G000082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E0AtanDown ^ 2) 3 q11EdgeS003G000082E0AtanP3 q11EdgeS003G000082E0AtanP4 q11EdgeS003G000082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6e1f3874dae1edcb : q11EdgeS003G000082E0AtanP5 = N3.frac (73988520975192154089712750116864967598007976049099013996304900139162400377092615407195398422248348376035387601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanP5_exact : (q11EdgeS003G000082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G000082E0AtanP5 = N3.frac (73988520975192154089712750116864967598007976049099013996304900139162400377092615407195398422248348376035387601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e1f3874dae1edcb
  have hBridge2 : q11EdgeS003G000082E0AtanP4 = N3.frac (7858351971152279073242894570568712600028157806509931013671158175735015752175620675721281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_376e441e1cd095d6
  have hBridge3 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97032324311 : Int) * (97032324311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E0AtanDown ^ 2) = (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) := pow_two q11EdgeS003G000082E0AtanDown
  have hBridge10 : (q11EdgeS003G000082E0AtanDown ^ 2) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7858351971152279073242894570568712600028157806509931013671158175735015752175620675721281 : Int) * (9415271961195081624721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (73988520975192154089712750116864967598007976049099013996304900139162400377092615407195398422248348376035387601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E0AtanP4 * (q11EdgeS003G000082E0AtanDown ^ 2)) = N3.frac (73988520975192154089712750116864967598007976049099013996304900139162400377092615407195398422248348376035387601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73988520975192154089712750116864967598007976049099013996304900139162400377092615407195398422248348376035387601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (73988520975192154089712750116864967598007976049099013996304900139162400377092615407195398422248348376035387601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082E0AtanP4 * (q11EdgeS003G000082E0AtanDown ^ 2)) = q11EdgeS003G000082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E0AtanDown ^ 2) 4 q11EdgeS003G000082E0AtanP4 q11EdgeS003G000082E0AtanP5 q11EdgeS003G000082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c80bdacbdece11f7 : q11EdgeS003G000082E0AtanP6 = N3.frac (696622046988020865870608207474511150733685116851427922562931174005759025305537388609160962897145388361572997018418160834794058484321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanP6_exact : (q11EdgeS003G000082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G000082E0AtanP6 = N3.frac (696622046988020865870608207474511150733685116851427922562931174005759025305537388609160962897145388361572997018418160834794058484321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c80bdacbdece11f7
  have hBridge2 : q11EdgeS003G000082E0AtanP5 = N3.frac (73988520975192154089712750116864967598007976049099013996304900139162400377092615407195398422248348376035387601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e1f3874dae1edcb
  have hBridge3 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97032324311 : Int) * (97032324311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9415271961195081624721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E0AtanDown ^ 2) = (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanDown) := pow_two q11EdgeS003G000082E0AtanDown
  have hBridge10 : (q11EdgeS003G000082E0AtanDown ^ 2) = N3.frac (9415271961195081624721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73988520975192154089712750116864967598007976049099013996304900139162400377092615407195398422248348376035387601 : Int) * (9415271961195081624721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (696622046988020865870608207474511150733685116851427922562931174005759025305537388609160962897145388361572997018418160834794058484321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E0AtanP5 * (q11EdgeS003G000082E0AtanDown ^ 2)) = N3.frac (696622046988020865870608207474511150733685116851427922562931174005759025305537388609160962897145388361572997018418160834794058484321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (696622046988020865870608207474511150733685116851427922562931174005759025305537388609160962897145388361572997018418160834794058484321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (696622046988020865870608207474511150733685116851427922562931174005759025305537388609160962897145388361572997018418160834794058484321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082E0AtanP5 * (q11EdgeS003G000082E0AtanDown ^ 2)) = q11EdgeS003G000082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E0AtanDown ^ 2) 5 q11EdgeS003G000082E0AtanP5 q11EdgeS003G000082E0AtanP6 q11EdgeS003G000082E0AtanP5_exact hBridge19
def q11EdgeS003G000082E0AtanSeries : QI := ⟨((1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973 : Rat) / (3465 * 2 ^ 520)), ((1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G000082E0AtanShifted : QI := ⟨((1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973 : Rat) / (3465 * 2 ^ 520)), ((1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G000082E0AtanPositive : QI := ⟨((336361300290747840747966032150530522957213968810769014272449837934911342154221865659396218110470543495555737819481601184987086971101069261131472970175426401475157271063213889 : Rat) / (66089630126953125 * 2 ^ 520)), ((336361300290954843235994921805733637149180391466902946447460022804395232228837931601481122851414150613690638984697955568724010932017094519836199650318280479325049363197151423 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS003G000082E0AtanValue : QI := ⟨((1630327231409 : Rat) / 1099511627776), ((1630327231411 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_48b781f7cdc83a17 : q11EdgeS003G000082E0AtanSeries.lo = N3.frac (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b3b6b68a4aeccee : q11EdgeS003G000082E0AtanSeries.hi = N3.frac (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanSeries_exact : atser q11EdgeS003G000082E0AtanRatio = q11EdgeS003G000082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082E0AtanRatio q11EdgeS003G000082E0AtanDown q11EdgeS003G000082E0AtanUp q11EdgeS003G000082E0AtanH0 q11EdgeS003G000082E0AtanP6 q11EdgeS003G000082E0AtanSeries
    q11EdgeS003G000082E0AtanDown_exact q11EdgeS003G000082E0AtanUp_exact q11EdgeS003G000082E0AtanH0_exact q11EdgeS003G000082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082E0AtanDown = N3.frac (97032324311) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082E0AtanUp = N3.frac (12129040539) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G000082E0AtanH0 = N3.frac (8924375681249304115717164455037063558184608923801188053879983025466550273254393517341232361894559205599155098352863032706773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_785918f4b8c666ff
  have hBridge7 : q11EdgeS003G000082E0AtanP6 = N3.frac (696622046988020865870608207474511150733685116851427922562931174005759025305537388609160962897145388361572997018418160834794058484321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c80bdacbdece11f7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (97032324311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97032324311 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G000082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (97032324311 : Int) * (8924375681249304115717164455037063558184608923801188053879983025466550273254393517341232361894559205599155098352863032706773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (865952915376184038599334973750477928702888591502981566131181454798245278196805981180270460991761387224087744570964107704966597902258403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanH0) = N3.frac (865952915376184038599334973750477928702888591502981566131181454798245278196805981180270460991761387224087744570964107704966597902258403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (97032324311 : Int) * (696622046988020865870608207474511150733685116851427922562931174005759025305537388609160962897145388361572997018418160834794058484321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (67594856385534321389191886950485140244176739850481685385567331982898782725162159755660143777436849459618195976791387022333895575746536380627831 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanP6) = N3.frac (67594856385534321389191886950485140244176739850481685385567331982898782725162159755660143777436849459618195976791387022333895575746536380627831) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (67594856385534321389191886950485140244176739850481685385567331982898782725162159755660143777436849459618195976791387022333895575746536380627831 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5199604337348793953014760534652703095705903065421668106582102460222983286550935365820011059802834573816784305907029770948761198134348952355987 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanP6) / (13 : Rat)) = N3.frac (5199604337348793953014760534652703095705903065421668106582102460222983286550935365820011059802834573816784305907029770948761198134348952355987) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((865952915376184038599334973750477928702888591502981566131181454798245278196805981180270460991761387224087744570964107704966597902258403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (5199604337348793953014760534652703095705903065421668106582102460222983286550935365820011059802834573816784305907029770948761198134348952355987 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanH0) - ((q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanP6) / (13 : Rat))) = N3.frac (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((865952915376184038599334973750477928702888591502981566131181454798245278196805981180270460991761387224087744570964107704966597902258403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (5199604337348793953014760534652703095705903065421668106582102460222983286550935365820011059802834573816784305907029770948761198134348952355987 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1046872837968848924299528620452672739251307675611829859920354920281213403342998213630653679914012092742702825251067155417982963607283564742876299729794265491883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanH0) + ((q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanP6) / (13 : Rat))) = N3.frac (1046872837968848924299528620452672739251307675611829859920354920281213403342998213630653679914012092742702825251067155417982963607283564742876299729794265491883) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12129040539 : Int) * 1099511627776 - (97032324311 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G000082E0AtanUp - q11EdgeS003G000082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((1046872837968848924299528620452672739251307675611829859920354920281213403342998213630653679914012092742702825251067155417982963607283564742876299729794265491883 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanH0) + ((q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G000082E0AtanUp - q11EdgeS003G000082E0AtanDown)) = N3.frac (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G000082E0AtanSeries.lo = N3.frac (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48b781f7cdc83a17
  have hBridge52 : q11EdgeS003G000082E0AtanSeries.hi = N3.frac (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b3b6b68a4aeccee
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanH0) - ((q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanP6) / (13 : Rat))) = q11EdgeS003G000082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanH0) + ((q11EdgeS003G000082E0AtanDown * q11EdgeS003G000082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G000082E0AtanUp - q11EdgeS003G000082E0AtanDown)) = q11EdgeS003G000082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_24efeb198b09428e : q11EdgeS003G000082E0AtanShifted.lo = N3.frac (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0060f47409593efc : q11EdgeS003G000082E0AtanShifted.hi = N3.frac (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanShifted_exact : atanS q11EdgeS003G000082E0AtanReduced = q11EdgeS003G000082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082E0AtanReduced q11EdgeS003G000082E0AtanRatio q11EdgeS003G000082E0AtanIndex q11EdgeS003G000082E0AtanSeries q11EdgeS003G000082E0AtanShifted
    q11EdgeS003G000082E0AtanIndex_exact q11EdgeS003G000082E0AtanRatio_exact q11EdgeS003G000082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082E0AtanSeries.lo = N3.frac (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48b781f7cdc83a17
  have hBridge5 : q11EdgeS003G000082E0AtanSeries.hi = N3.frac (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b3b6b68a4aeccee
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G000082E0AtanSeries.lo) = N3.frac (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G000082E0AtanSeries.hi) = N3.frac (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G000082E0AtanShifted.lo = N3.frac (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24efeb198b09428e
  have hBridge17 : q11EdgeS003G000082E0AtanShifted.hi = N3.frac (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0060f47409593efc
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G000082E0AtanSeries.lo) = q11EdgeS003G000082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G000082E0AtanSeries.hi) = q11EdgeS003G000082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G000082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1a8697e352b58c80 : q11EdgeS003G000082E0AtanPositive.lo = N3.frac (336361300290747840747966032150530522957213968810769014272449837934911342154221865659396218110470543495555737819481601184987086971101069261131472970175426401475157271063213889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77841c15d6dc6e46 : q11EdgeS003G000082E0AtanPositive.hi = N3.frac (336361300290954843235994921805733637149180391466902946447460022804395232228837931601481122851414150613690638984697955568724010932017094519836199650318280479325049363197151423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E0AtanPositive_exact : atanP q11EdgeS003G000082E0AtanMagnitude = q11EdgeS003G000082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082E0AtanMagnitude q11EdgeS003G000082E0AtanReduced q11EdgeS003G000082E0AtanShifted q11EdgeS003G000082E0AtanPositive
    q11EdgeS003G000082E0AtanReduced_exact q11EdgeS003G000082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082E0AtanMagnitude = N3.frac (12025548332811750012049) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (1 : Int) * 1061259268550000000000 < (12025548332811750012049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10964289064261750012048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082E0AtanShifted.lo = N3.frac (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24efeb198b09428e
  have hBridge24 : q11EdgeS003G000082E0AtanShifted.hi = N3.frac (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0060f47409593efc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (1046872837979665783026373533534409973652540996861248752484689045318940382208100126705664167787728953389817824931135955734318637555616291978605033638380560951723 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (336361300290747840747966032150530522957213968810769014272449837934911342154221865659396218110470543495555737819481601184987086971101069261131472970175426401475157271063213889 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082E0AtanShifted.hi) = N3.frac (336361300290747840747966032150530522957213968810769014272449837934911342154221865659396218110470543495555737819481601184987086971101069261131472970175426401475157271063213889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (1046872837968812891041470793310578346960802532379376618012111548121234789372948868356477881931926960066058391607470605102743027890970889827773228691554438501973 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (336361300290954843235994921805733637149180391466902946447460022804395232228837931601481122851414150613690638984697955568724010932017094519836199650318280479325049363197151423 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082E0AtanShifted.lo) = N3.frac (336361300290954843235994921805733637149180391466902946447460022804395232228837931601481122851414150613690638984697955568724010932017094519836199650318280479325049363197151423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082E0AtanPositive.lo = N3.frac (336361300290747840747966032150530522957213968810769014272449837934911342154221865659396218110470543495555737819481601184987086971101069261131472970175426401475157271063213889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a8697e352b58c80
  have hBridge46 : q11EdgeS003G000082E0AtanPositive.hi = N3.frac (336361300290954843235994921805733637149180391466902946447460022804395232228837931601481122851414150613690638984697955568724010932017094519836199650318280479325049363197151423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77841c15d6dc6e46
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (336361300290747840747966032150530522957213968810769014272449837934911342154221865659396218110470543495555737819481601184987086971101069261131472970175426401475157271063213889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (336361300290747840747966032150530522957213968810769014272449837934911342154221865659396218110470543495555737819481601184987086971101069261131472970175426401475157271063213889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082E0AtanShifted.hi) = q11EdgeS003G000082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (336361300290954843235994921805733637149180391466902946447460022804395232228837931601481122851414150613690638984697955568724010932017094519836199650318280479325049363197151423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (336361300290954843235994921805733637149180391466902946447460022804395232228837931601481122851414150613690638984697955568724010932017094519836199650318280479325049363197151423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082E0AtanShifted.lo) = q11EdgeS003G000082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082E0AtanValue_exact : atanI q11EdgeS003G000082E0AtanArgument = q11EdgeS003G000082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082E0AtanArgument q11EdgeS003G000082E0AtanMagnitude q11EdgeS003G000082E0AtanPositive q11EdgeS003G000082E0AtanValue
    q11EdgeS003G000082E0AtanMagnitude_exact q11EdgeS003G000082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082E0AtanArgument = N3.frac (12025548332811750012049) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (0 : Int) * 1061259268550000000000 ≤ (12025548332811750012049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12025548332811750012049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082E0AtanPositive.lo = N3.frac (336361300290747840747966032150530522957213968810769014272449837934911342154221865659396218110470543495555737819481601184987086971101069261131472970175426401475157271063213889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a8697e352b58c80
  have hBridge10 : q11EdgeS003G000082E0AtanPositive.hi = N3.frac (336361300290954843235994921805733637149180391466902946447460022804395232228837931601481122851414150613690638984697955568724010932017094519836199650318280479325049363197151423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77841c15d6dc6e46
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1630327231409 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (336361300290747840747966032150530522957213968810769014272449837934911342154221865659396218110470543495555737819481601184987086971101069261131472970175426401475157271063213889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 88345940969128460760744081042972102652088918675343237278249901338990456092508613953222537166028823455266622606474312280278939072576091232553394044418927532316365288441380864 rfl
  have hInt13 : (336361300290747840747966032150530522957213968810769014272449837934911342154221865659396218110470543495555737819481601184987086971101069261131472970175426401475157271063213889 : Int) * 1099511627776 < ((1630327231409 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 138500028158074170831169964947180518596524375115441152632942190470071615998335332700188080232156334635289824603565600640659816806053766506042272917524829267683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS003G000082E0AtanPositive.lo) = N3.frac (1630327231409) 1099511627776 := root129_rdn_cert (1630327231409 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1630327231411 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (336361300290954843235994921805733637149180391466902946447460022804395232228837931601481122851414150613690638984697955568724010932017094519836199650318280479325049363197151423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 89101614408252247675093508166227798384900901697587322591975894479689146224793222212616976449369174688623095075493005381256519436311778923003710433649451140452188709084725247 rfl
  have hInt17 : (336361300290954843235994921805733637149180391466902946447460022804395232228837931601481122851414150613690638984697955568724010932017094519836199650318280479325049363197151423 : Int) * 1099511627776 ≤ (1630327231411 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 137744354718950383916820537823924822863712392093197067319216197329372925866050724440793640948815983401933352134546907539682236442318078815591956528294305659547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS003G000082E0AtanPositive.hi) = N3.frac (1630327231411) 1099511627776 := root129_rup_cert (1630327231411 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082E0AtanValue.lo = N3.frac (1630327231409) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G000082E0AtanValue.hi = N3.frac (1630327231411) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1630327231409 : Int) * 1099511627776 = (1630327231409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082E0AtanPositive.lo) = q11EdgeS003G000082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1630327231411 : Int) * 1099511627776 = (1630327231411 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082E0AtanPositive.hi) = q11EdgeS003G000082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082E0 : EV := ⟨⟨((4949897215 : Rat) / 549755813888), ((2474948701 : Rat) / 274877906944)⟩, ⟨((1919572267999 : Rat) / 2199023255552), ((1919572268311 : Rat) / 2199023255552)⟩, ⟨((1630327231409 : Rat) / 1099511627776), ((1630327231411 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G000082E0AtU_exact : edge q11EdgeS003G000082E0U q11EdgeS003G000082Y = q11EdgeS003G000082E0 := by
  refine q11Edge082_exact q11EdgeS003G000082E0U q11EdgeS003G000082Y q11EdgeS003G000082E0LogArgument q11EdgeS003G000082E0AtanArgument q11EdgeS003G000082E0LogValue q11EdgeS003G000082E0AtanValue q11EdgeS003G000082E0
    q11EdgeS003G000082E0LogArgument_exact q11EdgeS003G000082E0AtanArgument_exact q11EdgeS003G000082E0LogValue_exact q11EdgeS003G000082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082E0U = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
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
  have hInt18 : (0 : Int) * 5042953842797936005000 ≤ (12025548332811750012049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12025548332811750012049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082E0LogValue.lo = N3.frac (1919572267999) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G000082E0LogValue.hi = N3.frac (1919572268311) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1919572267999 : Int) * (2199023255552 : Int) = (1919572267999 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.lo) = N3.frac (1919572267999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1919572268311 : Int) * (2199023255552 : Int) = (1919572268311 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.hi) = N3.frac (1919572268311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082E0AtanValue.lo = N3.frac (1630327231409) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G000082E0AtanValue.hi = N3.frac (1630327231411) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1919572267999 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-279450987553 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.lo) - (1 : Rat)) = N3.frac (-279450987553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12025548332811750012049 : Int) * (-279450987553 : Int) * (11089572776987986062221256949760000 : Int) = (-3360551357470576254109252699026097 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3360551357470576254109252699026097) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (1630327231409 : Int) * (8663728732021864111110356992 : Int) = (2703437320472284259198359375 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082E0AtanValue.lo) = N3.frac (2703437320472284259198359375) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3360551357470576254109252699026097 : Int) * 8663728732021864111110356992 + (2703437320472284259198359375 : Int) * 11089572776987986062221256949760000) * (11089572776987986062221256949760000 : Int) = (99848412733947597664647300973903 : Int) * 11089572776987986062221256949760000 * 8663728732021864111110356992 := rfl
  have hBridge57 : ((q11EdgeS003G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082E0AtanValue.lo)) = N3.frac (99848412733947597664647300973903) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1919572268311 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-279450987241 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.hi) - (1 : Rat)) = N3.frac (-279450987241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12025548332811750012049 : Int) * (-279450987241 : Int) * (11089572776987986062221256949760000 : Int) = (-3360551353718605174271986695266809 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3360551353718605174271986695266809) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (1630327231411 : Int) * (8663728732021864111110356992 : Int) = (2703437320475600694412578125 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082E0AtanValue.hi) = N3.frac (2703437320475600694412578125) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3360551353718605174271986695266809 : Int) * 8663728732021864111110356992 + (2703437320475600694412578125 : Int) * 11089572776987986062221256949760000) * (11089572776987986062221256949760000 : Int) = (99848416490163714576113304733191 : Int) * 11089572776987986062221256949760000 * 8663728732021864111110356992 := rfl
  have hBridge77 : ((q11EdgeS003G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082E0AtanValue.hi)) = N3.frac (99848416490163714576113304733191) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11089572776987986062221256949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (9899794430 : Int) * 11089572776987986062221256949760000 ≤ (99848412733947597664647300973903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7247312926845457083908239789129728 rfl
  have hInt80 : (99848412733947597664647300973903 : Int) * 1099511627776 < ((9899794430 : Int)+1) * 11089572776987986062221256949760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3842259850142528978313017160630271 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082E0AtanValue.lo))) = N3.frac (9899794430) 1099511627776 := root129_rdn_cert (9899794430 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11089572776987986062221256949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((9899794804 : Int)-1) * 11089572776987986062221256949760000 < (99848416490163714576113304733191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839964094098563347239881687433215 rfl
  have hInt84 : (99848416490163714576113304733191 : Int) * 1099511627776 ≤ (9899794804 : Int) * 11089572776987986062221256949760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10249608682889422714981375262326784 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082E0AtanValue.hi))) = N3.frac (9899794804) 1099511627776 := root129_rup_cert (9899794804 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082E0.g.lo = N3.frac (4949897215) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9899794430 : Int) * 549755813888 = (4949897215 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082E0AtanValue.lo))) = q11EdgeS003G000082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082E0.g.hi = N3.frac (2474948701) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9899794804 : Int) * 274877906944 = (2474948701 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082E0AtanValue.hi))) = q11EdgeS003G000082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082E0.l.lo = N3.frac (1919572267999) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1919572267999 : Int) * 2199023255552 = (1919572267999 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.lo) = q11EdgeS003G000082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082E0.l.hi = N3.frac (1919572268311) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1919572268311 : Int) * 2199023255552 = (1919572268311 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E0LogValue.hi) = q11EdgeS003G000082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082E0.a.lo = N3.frac (1630327231409) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1630327231409 : Int) * 1099511627776 = (1630327231409 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G000082E0AtanValue.lo = q11EdgeS003G000082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082E0.a.hi = N3.frac (1630327231411) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1630327231411 : Int) * 1099511627776 = (1630327231411 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G000082E0AtanValue.hi = q11EdgeS003G000082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082E0_exact : edge (q11EdgeS003G000082X) q11EdgeS003G000082Y = q11EdgeS003G000082E0 := by
  rw [q11EdgeS003G000082E0U_exact]
  exact q11EdgeS003G000082E0AtU_exact

end Li2Lean.P0.Q11Data
end
