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
def q11EdgeS003G000082E2U : Rat := ((1939640647215878002049 : Rat) / 5042953842797936005000)
def q11EdgeS003G000082E2LogArgument : Rat := ((4888477075415311123283882683174668048198401 : Rat) / 25431383460590469848806464288075360025000000)
def q11EdgeS003G000082E2AtanArgument : Rat := ((1939640647215878002049 : Rat) / 1061259268550000000000)
theorem q11EdgeS003G000082E2U_exact : q11EdgeS003G000082X - 2 = q11EdgeS003G000082E2U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 1 - (2 : Int) * 5042953842797936005000) * (5042953842797936005000 : Int) = (1939640647215878002049 : Int) * 5042953842797936005000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082X - (2 : Rat)) = N3.frac (1939640647215878002049) (5042953842797936005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082E2U = N3.frac (1939640647215878002049) (5042953842797936005000) := rfl
  have hInt9 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1939640647215878002049 : Int) * 5042953842797936005000 = (1939640647215878002049 : Int) * 5042953842797936005000 := rfl
  have hBridge12 : (q11EdgeS003G000082X - (2 : Rat)) = q11EdgeS003G000082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082E2LogArgument_exact : q11EdgeS003G000082E2U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082E2LogArgument := by
  have hBridge1 : q11EdgeS003G000082E2U = N3.frac (1939640647215878002049) (5042953842797936005000) := rfl
  have hInt2 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1939640647215878002049 : Int) * (1939640647215878002049 : Int) * (25431383460590469848806464288075360025000000 : Int) = (3762205840332030104181382683174668048198401 : Int) * 5042953842797936005000 * 5042953842797936005000 := rfl
  have hBridge6 : (q11EdgeS003G000082E2U * q11EdgeS003G000082E2U) = N3.frac (3762205840332030104181382683174668048198401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2U ^ 2) = (q11EdgeS003G000082E2U * q11EdgeS003G000082E2U) := pow_two q11EdgeS003G000082E2U
  have hBridge8 : (q11EdgeS003G000082E2U ^ 2) = N3.frac (3762205840332030104181382683174668048198401) (25431383460590469848806464288075360025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3762205840332030104181382683174668048198401 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 25431383460590469848806464288075360025000000) * (25431383460590469848806464288075360025000000 : Int) = (4888477075415311123283882683174668048198401 : Int) * 25431383460590469848806464288075360025000000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082E2U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (4888477075415311123283882683174668048198401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082E2LogArgument = N3.frac (4888477075415311123283882683174668048198401) (25431383460590469848806464288075360025000000) := rfl
  have hInt23 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4888477075415311123283882683174668048198401 : Int) * 25431383460590469848806464288075360025000000 = (4888477075415311123283882683174668048198401 : Int) * 25431383460590469848806464288075360025000000 := rfl
  have hBridge26 : ((q11EdgeS003G000082E2U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082E2AtanArgument_exact : q11EdgeS003G000082E2U / q11EdgeS003G000082Y = q11EdgeS003G000082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G000082E2U = N3.frac (1939640647215878002049) (5042953842797936005000) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1939640647215878002049 : Int) * 1008590768559587201 * (1061259268550000000000 : Int) = (1939640647215878002049 : Int) * 5042953842797936005000 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082E2U / q11EdgeS003G000082Y) = N3.frac (1939640647215878002049) (1061259268550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082E2AtanArgument = N3.frac (1939640647215878002049) (1061259268550000000000) := rfl
  have hInt10 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1939640647215878002049 : Int) * 1061259268550000000000 = (1939640647215878002049 : Int) * 1061259268550000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082E2U / q11EdgeS003G000082Y) = q11EdgeS003G000082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082E2LogK : Int := -2
def q11EdgeS003G000082E2LogDown : Rat := ((422701139705 : Rat) / 549755813888)
def q11EdgeS003G000082E2LogUp : Rat := ((845402279411 : Rat) / 1099511627776)
def q11EdgeS003G000082E2LogY : Rat := ((-127054674183 : Rat) / 972456953593)
theorem q11EdgeS003G000082E2LogK_exact : logRed q11EdgeS003G000082E2LogArgument = q11EdgeS003G000082E2LogK := by
  have hBridge1 : q11EdgeS003G000082E2LogArgument = N3.frac (4888477075415311123283882683174668048198401) (25431383460590469848806464288075360025000000) := rfl
  have hInt2 : (25431383460590469848806464288075360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1898721529020069961178362249033837060361601 : Int) * 4888477075415311123283882683174668048198401 + (-364976474111039643285333024590859271171106 : Int) * 25431383460590469848806464288075360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082E2LogArgument.num = (4888477075415311123283882683174668048198401 : Int) ∧ q11EdgeS003G000082E2LogArgument.den = (25431383460590469848806464288075360025000000 : Nat) := N3.canonical hInt2 (1898721529020069961178362249033837060361601) (-364976474111039643285333024590859271171106) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4888477075415311123283882683174668048198401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4888477075415311123283882683174668048198401 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4888477075415311123283882683174668048198401 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25431383460590469848806464288075360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25431383460590469848806464288075360025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25431383460590469848806464288075360025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3178922932573808731100808036009420003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4888477075415311123283882683174668048198401 : Int) * 8 * (3178922932573808731100808036009420003125000 : Int) = (4888477075415311123283882683174668048198401 : Int) * 25431383460590469848806464288075360025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G000082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4888477075415311123283882683174668048198401) (3178922932573808731100808036009420003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3178922932573808731100808036009420003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3178922932573808731100808036009420003124999 rfl
  have hInt42 : (4 : Int) * 3178922932573808731100808036009420003125000 < (4888477075415311123283882683174668048198401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949739495950698445448415905486324132095202 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G000082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G000082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4888477075415311123283882683174668048198401 : Int) - (Nat.log2 25431383460590469848806464288075360025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G000082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G000082E2LogDown_exact : rdn (q11EdgeS003G000082E2LogArgument / pow2z q11EdgeS003G000082E2LogK) = q11EdgeS003G000082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G000082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G000082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G000082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G000082E2LogArgument = N3.frac (4888477075415311123283882683174668048198401) (25431383460590469848806464288075360025000000) := rfl
  have hInt11 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4888477075415311123283882683174668048198401 : Int) * 4 * (6357845865147617462201616072018840006250000 : Int) = (4888477075415311123283882683174668048198401 : Int) * 25431383460590469848806464288075360025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082E2LogArgument / pow2z q11EdgeS003G000082E2LogK) = N3.frac (4888477075415311123283882683174668048198401) (6357845865147617462201616072018840006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6357845865147617462201616072018840006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (845402279410 : Int) * 6357845865147617462201616072018840006250000 ≤ (4888477075415311123283882683174668048198401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2309365719375119252379691255232061397886176 rfl
  have hInt19 : (4888477075415311123283882683174668048198401 : Int) * 1099511627776 < ((845402279410 : Int)+1) * 6357845865147617462201616072018840006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4048480145772498209821924816786778608363823 rfl
  have hBridge20 : (rdn (q11EdgeS003G000082E2LogArgument / pow2z q11EdgeS003G000082E2LogK)) = N3.frac (845402279410) 1099511627776 := root129_rdn_cert (845402279410 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G000082E2LogDown = N3.frac (422701139705) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (845402279410 : Int) * 549755813888 = (422701139705 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G000082E2LogArgument / pow2z q11EdgeS003G000082E2LogK)) = q11EdgeS003G000082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G000082E2LogUp_exact : rup (q11EdgeS003G000082E2LogArgument / pow2z q11EdgeS003G000082E2LogK) = q11EdgeS003G000082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G000082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G000082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G000082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G000082E2LogArgument = N3.frac (4888477075415311123283882683174668048198401) (25431383460590469848806464288075360025000000) := rfl
  have hInt18 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4888477075415311123283882683174668048198401 : Int) * 4 * (6357845865147617462201616072018840006250000 : Int) = (4888477075415311123283882683174668048198401 : Int) * 25431383460590469848806464288075360025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G000082E2LogArgument / pow2z q11EdgeS003G000082E2LogK) = N3.frac (4888477075415311123283882683174668048198401) (6357845865147617462201616072018840006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6357845865147617462201616072018840006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((845402279411 : Int)-1) * 6357845865147617462201616072018840006250000 < (4888477075415311123283882683174668048198401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2309365719375119252379691255232061397886175 rfl
  have hInt26 : (4888477075415311123283882683174668048198401 : Int) * 1099511627776 ≤ (845402279411 : Int) * 6357845865147617462201616072018840006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4048480145772498209821924816786778608363824 rfl
  have hBridge27 : (rup (q11EdgeS003G000082E2LogArgument / pow2z q11EdgeS003G000082E2LogK)) = N3.frac (845402279411) 1099511627776 := root129_rup_cert (845402279411 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G000082E2LogUp = N3.frac (845402279411) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (845402279411 : Int) * 1099511627776 = (845402279411 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G000082E2LogArgument / pow2z q11EdgeS003G000082E2LogK)) = q11EdgeS003G000082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G000082E2LogY_exact : logCoordinate q11EdgeS003G000082E2LogDown = q11EdgeS003G000082E2LogY := by
  have hBridge1 : q11EdgeS003G000082E2LogDown = N3.frac (422701139705) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((422701139705 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127054674183 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082E2LogDown - (1 : Rat)) = N3.frac (-127054674183) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((422701139705 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (972456953593 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082E2LogDown + (1 : Rat)) = N3.frac (972456953593) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-127054674183 : Int) * 549755813888 * (972456953593 : Int) = (-127054674183 : Int) * 549755813888 * (972456953593 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082E2LogDown - (1 : Rat)) / (q11EdgeS003G000082E2LogDown + (1 : Rat))) = N3.frac (-127054674183) (972456953593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082E2LogDown = ((q11EdgeS003G000082E2LogDown - (1 : Rat)) / (q11EdgeS003G000082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082E2LogDown = N3.frac (-127054674183) (972456953593) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt23 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-127054674183 : Int) * 972456953593 = (-127054674183 : Int) * 972456953593 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082E2LogDown = q11EdgeS003G000082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082E2LogH0 : Rat := ((292856076193664416787553559078202806935285914806158677502073389874960092475931298017983505586877764743749812384211991350348 : Rat) / 291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865)
def q11EdgeS003G000082E2LogH1 : Rat := ((311102653192589242943812970912086235481656560429284490985489013728222809906134030379630373617292641 : Rat) / 923730052461549307843667196594216685807061279733759985529510948717426028334318753089818577623593155)
def q11EdgeS003G000082E2LogH2 : Rat := ((65924495956062253158363862577886649787914773515371829079998147629879081568 : Rat) / 325598987840988597903692683206362626418722039742031653731061395733140782865)
def q11EdgeS003G000082E2LogH3 : Rat := ((9969694104491029035805760465532711438228587941591 : Rat) / 68860832621328503511365132795504403479528366546477)
def q11EdgeS003G000082E2LogH4 : Rat := ((10547683804590894292163540 : Rat) / 93621580132546437405355251)
def q11EdgeS003G000082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082E2LogP1 : Rat := ((16142890231748286717489 : Rat) / 945672526591378155609649)
def q11EdgeS003G000082E2LogP2 : Rat := ((260592905034274254045040402911488462498465121 : Rat) / 894296527549720824822923802539018227006861903201)
def q11EdgeS003G000082E2LogP3 : Rat := ((4206722661140694785307514738758918422390702154495204892093847201169 : Rat) / 845711656729840514035565410925617211477200103226056243457302326579586449)
def q11EdgeS003G000082E2LogP4 : Rat := ((67908662154202279857784883364494441054247195903045964703986272133453141250335280853544641 : Rat) / 799766279187488578219625278436551243122996778990268385739836319235866691198544374969539894046401)
def q11EdgeS003G000082E2LogP5 : Rat := ((1096242078940166549006601170506273716863914667428894361568223793206261483314360054778136375451887900564216926449 : Rat) / 756316997921817858465790226644015150988749782772190135809432935066615287234592752453312768238248458274787134635649323249)
def q11EdgeS003G000082E2LogP6 : Rat := ((17696515547754648804295099232870001951845272801128566766295630176501549163573414174365317197354623299076878086299601134663254754966561 : Rat) / 715228206328731596014485709068146801063382472323198793360798402473504881791367612883832439977411054811411201253014618204404952827481199864429601)
theorem q11EdgeS003G000082E2LogH6_exact : hsum (q11EdgeS003G000082E2LogY ^ 2) 6 0 = q11EdgeS003G000082E2LogH6 := by
  have hBridge1 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt2 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge6 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge8 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082E2LogH5_exact : hsum (q11EdgeS003G000082E2LogY ^ 2) 5 1 = q11EdgeS003G000082E2LogH5 := by
  have hBridge1 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt2 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge6 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge8 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16142890231748286717489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 945672526591378155609649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH6)) = q11EdgeS003G000082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082E2LogY ^ 2) 5 0 q11EdgeS003G000082E2LogH6 q11EdgeS003G000082E2LogH5 q11EdgeS003G000082E2LogH6_exact hBridge32
theorem q11EdgeS003G000082E2LogH4_exact : hsum (q11EdgeS003G000082E2LogY ^ 2) 4 2 = q11EdgeS003G000082E2LogH4 := by
  have hBridge1 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt2 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge6 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge8 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E2LogH4 = N3.frac (10547683804590894292163540) (93621580132546437405355251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10402397792505159711706139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16142890231748286717489 : Int) * (1 : Int) * (10402397792505159711706139 : Int) = (16142890231748286717489 : Int) * 945672526591378155609649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH5) = N3.frac (16142890231748286717489) (10402397792505159711706139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10402397792505159711706139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93621580132546437405355251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10402397792505159711706139 + (16142890231748286717489 : Int) * 9) * (93621580132546437405355251 : Int) = (10547683804590894292163540 : Int) * 9 * 10402397792505159711706139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH5)) = N3.frac (10547683804590894292163540) (93621580132546437405355251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93621580132546437405355251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93621580132546437405355251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10547683804590894292163540 : Int) * 93621580132546437405355251 = (10547683804590894292163540 : Int) * 93621580132546437405355251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH5)) = q11EdgeS003G000082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082E2LogY ^ 2) 4 1 q11EdgeS003G000082E2LogH5 q11EdgeS003G000082E2LogH4 q11EdgeS003G000082E2LogH5_exact hBridge32
theorem q11EdgeS003G000082E2LogH3_exact : hsum (q11EdgeS003G000082E2LogY ^ 2) 3 3 = q11EdgeS003G000082E2LogH3 := by
  have hBridge1 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt2 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge6 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge8 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E2LogH3 = N3.frac (9969694104491029035805760465532711438228587941591) (68860832621328503511365132795504403479528366546477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082E2LogH4 = N3.frac (10547683804590894292163540) (93621580132546437405355251) := rfl
  have hInt19 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93621580132546437405355251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9837261803046929073052161827929200497075480935211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16142890231748286717489 : Int) * (10547683804590894292163540 : Int) * (9837261803046929073052161827929200497075480935211 : Int) = (18918900206299994679085519657644420164729572340 : Int) * 945672526591378155609649 * 93621580132546437405355251 := rfl
  have hBridge23 : ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH4) = N3.frac (18918900206299994679085519657644420164729572340) (9837261803046929073052161827929200497075480935211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9837261803046929073052161827929200497075480935211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68860832621328503511365132795504403479528366546477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9837261803046929073052161827929200497075480935211 + (18918900206299994679085519657644420164729572340 : Int) * 7) * (68860832621328503511365132795504403479528366546477 : Int) = (9969694104491029035805760465532711438228587941591 : Int) * 7 * 9837261803046929073052161827929200497075480935211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH4)) = N3.frac (9969694104491029035805760465532711438228587941591) (68860832621328503511365132795504403479528366546477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68860832621328503511365132795504403479528366546477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68860832621328503511365132795504403479528366546477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9969694104491029035805760465532711438228587941591 : Int) * 68860832621328503511365132795504403479528366546477 = (9969694104491029035805760465532711438228587941591 : Int) * 68860832621328503511365132795504403479528366546477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH4)) = q11EdgeS003G000082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082E2LogY ^ 2) 3 2 q11EdgeS003G000082E2LogH4 q11EdgeS003G000082E2LogH3 q11EdgeS003G000082E2LogH4_exact hBridge32
theorem q11EdgeS003G000082E2LogH2_exact : hsum (q11EdgeS003G000082E2LogY ^ 2) 2 4 = q11EdgeS003G000082E2LogH2 := by
  have hBridge1 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt2 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge6 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge8 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E2LogH2 = N3.frac (65924495956062253158363862577886649787914773515371829079998147629879081568) (325598987840988597903692683206362626418722039742031653731061395733140782865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082E2LogH3 = N3.frac (9969694104491029035805760465532711438228587941591) (68860832621328503511365132795504403479528366546477) := rfl
  have hInt19 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68860832621328503511365132795504403479528366546477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65119797568197719580738536641272525283744407948406330746212279146628156573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16142890231748286717489 : Int) * (9969694104491029035805760465532711438228587941591 : Int) * (65119797568197719580738536641272525283744407948406330746212279146628156573 : Int) = (160939677572906715525065187322824900834073113393099666757173696650184999 : Int) * 945672526591378155609649 * 68860832621328503511365132795504403479528366546477 := rfl
  have hBridge23 : ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH3) = N3.frac (160939677572906715525065187322824900834073113393099666757173696650184999) (65119797568197719580738536641272525283744407948406330746212279146628156573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65119797568197719580738536641272525283744407948406330746212279146628156573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (325598987840988597903692683206362626418722039742031653731061395733140782865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65119797568197719580738536641272525283744407948406330746212279146628156573 + (160939677572906715525065187322824900834073113393099666757173696650184999 : Int) * 5) * (325598987840988597903692683206362626418722039742031653731061395733140782865 : Int) = (65924495956062253158363862577886649787914773515371829079998147629879081568 : Int) * 5 * 65119797568197719580738536641272525283744407948406330746212279146628156573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH3)) = N3.frac (65924495956062253158363862577886649787914773515371829079998147629879081568) (325598987840988597903692683206362626418722039742031653731061395733140782865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (325598987840988597903692683206362626418722039742031653731061395733140782865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325598987840988597903692683206362626418722039742031653731061395733140782865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65924495956062253158363862577886649787914773515371829079998147629879081568 : Int) * 325598987840988597903692683206362626418722039742031653731061395733140782865 = (65924495956062253158363862577886649787914773515371829079998147629879081568 : Int) * 325598987840988597903692683206362626418722039742031653731061395733140782865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH3)) = q11EdgeS003G000082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082E2LogY ^ 2) 2 3 q11EdgeS003G000082E2LogH3 q11EdgeS003G000082E2LogH2 q11EdgeS003G000082E2LogH3_exact hBridge32
theorem q11EdgeS003G000082E2LogH1_exact : hsum (q11EdgeS003G000082E2LogY ^ 2) 1 5 = q11EdgeS003G000082E2LogH1 := by
  have hBridge1 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt2 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge6 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge8 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E2LogH1 = N3.frac (311102653192589242943812970912086235481656560429284490985489013728222809906134030379630373617292641) (923730052461549307843667196594216685807061279733759985529510948717426028334318753089818577623593155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082E2LogH2 = N3.frac (65924495956062253158363862577886649787914773515371829079998147629879081568) (325598987840988597903692683206362626418722039742031653731061395733140782865) := rfl
  have hInt19 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (325598987840988597903692683206362626418722039742031653731061395733140782865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (307910017487183102614555732198072228602353759911253328509836982905808676111439584363272859207864385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16142890231748286717489 : Int) * (65924495956062253158363862577886649787914773515371829079998147629879081568 : Int) * (307910017487183102614555732198072228602353759911253328509836982905808676111439584363272859207864385 : Int) = (1064211901802046776419079571338002293100933506010387491884010274138044598231482005452504803142752 : Int) * 945672526591378155609649 * 325598987840988597903692683206362626418722039742031653731061395733140782865 := rfl
  have hBridge23 : ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH2) = N3.frac (1064211901802046776419079571338002293100933506010387491884010274138044598231482005452504803142752) (307910017487183102614555732198072228602353759911253328509836982905808676111439584363272859207864385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (307910017487183102614555732198072228602353759911253328509836982905808676111439584363272859207864385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (923730052461549307843667196594216685807061279733759985529510948717426028334318753089818577623593155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 307910017487183102614555732198072228602353759911253328509836982905808676111439584363272859207864385 + (1064211901802046776419079571338002293100933506010387491884010274138044598231482005452504803142752 : Int) * 3) * (923730052461549307843667196594216685807061279733759985529510948717426028334318753089818577623593155 : Int) = (311102653192589242943812970912086235481656560429284490985489013728222809906134030379630373617292641 : Int) * 3 * 307910017487183102614555732198072228602353759911253328509836982905808676111439584363272859207864385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH2)) = N3.frac (311102653192589242943812970912086235481656560429284490985489013728222809906134030379630373617292641) (923730052461549307843667196594216685807061279733759985529510948717426028334318753089818577623593155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (923730052461549307843667196594216685807061279733759985529510948717426028334318753089818577623593155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (923730052461549307843667196594216685807061279733759985529510948717426028334318753089818577623593155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (311102653192589242943812970912086235481656560429284490985489013728222809906134030379630373617292641 : Int) * 923730052461549307843667196594216685807061279733759985529510948717426028334318753089818577623593155 = (311102653192589242943812970912086235481656560429284490985489013728222809906134030379630373617292641 : Int) * 923730052461549307843667196594216685807061279733759985529510948717426028334318753089818577623593155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH2)) = q11EdgeS003G000082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082E2LogY ^ 2) 1 4 q11EdgeS003G000082E2LogH2 q11EdgeS003G000082E2LogH1 q11EdgeS003G000082E2LogH2_exact hBridge32
theorem q11EdgeS003G000082E2LogH0_exact : hsum (q11EdgeS003G000082E2LogY ^ 2) 0 6 = q11EdgeS003G000082E2LogH0 := by
  have hBridge1 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt2 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge6 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge8 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082E2LogH0 = N3.frac (292856076193664416787553559078202806935285914806158677502073389874960092475931298017983505586877764743749812384211991350348) (291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082E2LogH1 = N3.frac (311102653192589242943812970912086235481656560429284490985489013728222809906134030379630373617292641) (923730052461549307843667196594216685807061279733759985529510948717426028334318753089818577623593155) := rfl
  have hInt19 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (923730052461549307843667196594216685807061279733759985529510948717426028334318753089818577623593155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16142890231748286717489 : Int) * (311102653192589242943812970912086235481656560429284490985489013728222809906134030379630373617292641 : Int) * (291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865 : Int) = (1674031993764541278224321820256973804617248438865475215441709874313206890613088323458089815152108307956765549487001899483 : Int) * 945672526591378155609649 * 923730052461549307843667196594216685807061279733759985529510948717426028334318753089818577623593155 := rfl
  have hBridge23 : ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH1) = N3.frac (1674031993764541278224321820256973804617248438865475215441709874313206890613088323458089815152108307956765549487001899483) (291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865 + (1674031993764541278224321820256973804617248438865475215441709874313206890613088323458089815152108307956765549487001899483 : Int) * 1) * (291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865 : Int) = (292856076193664416787553559078202806935285914806158677502073389874960092475931298017983505586877764743749812384211991350348 : Int) * 1 * 291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH1)) = N3.frac (292856076193664416787553559078202806935285914806158677502073389874960092475931298017983505586877764743749812384211991350348) (291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (292856076193664416787553559078202806935285914806158677502073389874960092475931298017983505586877764743749812384211991350348 : Int) * 291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865 = (292856076193664416787553559078202806935285914806158677502073389874960092475931298017983505586877764743749812384211991350348 : Int) * 291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082E2LogY ^ 2) * q11EdgeS003G000082E2LogH1)) = q11EdgeS003G000082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082E2LogY ^ 2) 0 5 q11EdgeS003G000082E2LogH1 q11EdgeS003G000082E2LogH0 q11EdgeS003G000082E2LogH1_exact hBridge32
theorem q11EdgeS003G000082E2LogP0_exact : (q11EdgeS003G000082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082E2LogP0 := by
  have hBridge1 : q11EdgeS003G000082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082E2LogP1_exact : (q11EdgeS003G000082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082E2LogP1 := by
  have hBridge1 : q11EdgeS003G000082E2LogP1 = N3.frac (16142890231748286717489) (945672526591378155609649) := rfl
  have hBridge2 : q11EdgeS003G000082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt4 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge8 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge10 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16142890231748286717489 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 1 * 945672526591378155609649 := rfl
  have hBridge15 : (q11EdgeS003G000082E2LogP0 * (q11EdgeS003G000082E2LogY ^ 2)) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16142890231748286717489 : Int) * 945672526591378155609649 = (16142890231748286717489 : Int) * 945672526591378155609649 := rfl
  have hBridge19 : (q11EdgeS003G000082E2LogP0 * (q11EdgeS003G000082E2LogY ^ 2)) = q11EdgeS003G000082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E2LogY ^ 2) 0 q11EdgeS003G000082E2LogP0 q11EdgeS003G000082E2LogP1 q11EdgeS003G000082E2LogP0_exact hBridge19
theorem q11EdgeS003G000082E2LogP2_exact : (q11EdgeS003G000082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082E2LogP2 := by
  have hBridge1 : q11EdgeS003G000082E2LogP2 = N3.frac (260592905034274254045040402911488462498465121) (894296527549720824822923802539018227006861903201) := rfl
  have hBridge2 : q11EdgeS003G000082E2LogP1 = N3.frac (16142890231748286717489) (945672526591378155609649) := rfl
  have hBridge3 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt4 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge8 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge10 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge9.trans hBridge8
  have hInt11 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (894296527549720824822923802539018227006861903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16142890231748286717489 : Int) * (16142890231748286717489 : Int) * (894296527549720824822923802539018227006861903201 : Int) = (260592905034274254045040402911488462498465121 : Int) * 945672526591378155609649 * 945672526591378155609649 := rfl
  have hBridge15 : (q11EdgeS003G000082E2LogP1 * (q11EdgeS003G000082E2LogY ^ 2)) = N3.frac (260592905034274254045040402911488462498465121) (894296527549720824822923802539018227006861903201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (894296527549720824822923802539018227006861903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (894296527549720824822923802539018227006861903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (260592905034274254045040402911488462498465121 : Int) * 894296527549720824822923802539018227006861903201 = (260592905034274254045040402911488462498465121 : Int) * 894296527549720824822923802539018227006861903201 := rfl
  have hBridge19 : (q11EdgeS003G000082E2LogP1 * (q11EdgeS003G000082E2LogY ^ 2)) = q11EdgeS003G000082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E2LogY ^ 2) 1 q11EdgeS003G000082E2LogP1 q11EdgeS003G000082E2LogP2 q11EdgeS003G000082E2LogP1_exact hBridge19
theorem q11EdgeS003G000082E2LogP3_exact : (q11EdgeS003G000082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082E2LogP3 := by
  have hBridge1 : q11EdgeS003G000082E2LogP3 = N3.frac (4206722661140694785307514738758918422390702154495204892093847201169) (845711656729840514035565410925617211477200103226056243457302326579586449) := rfl
  have hBridge2 : q11EdgeS003G000082E2LogP2 = N3.frac (260592905034274254045040402911488462498465121) (894296527549720824822923802539018227006861903201) := rfl
  have hBridge3 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt4 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge8 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge10 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge9.trans hBridge8
  have hInt11 : (894296527549720824822923802539018227006861903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (845711656729840514035565410925617211477200103226056243457302326579586449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (260592905034274254045040402911488462498465121 : Int) * (16142890231748286717489 : Int) * (845711656729840514035565410925617211477200103226056243457302326579586449 : Int) = (4206722661140694785307514738758918422390702154495204892093847201169 : Int) * 894296527549720824822923802539018227006861903201 * 945672526591378155609649 := rfl
  have hBridge15 : (q11EdgeS003G000082E2LogP2 * (q11EdgeS003G000082E2LogY ^ 2)) = N3.frac (4206722661140694785307514738758918422390702154495204892093847201169) (845711656729840514035565410925617211477200103226056243457302326579586449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (845711656729840514035565410925617211477200103226056243457302326579586449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (845711656729840514035565410925617211477200103226056243457302326579586449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4206722661140694785307514738758918422390702154495204892093847201169 : Int) * 845711656729840514035565410925617211477200103226056243457302326579586449 = (4206722661140694785307514738758918422390702154495204892093847201169 : Int) * 845711656729840514035565410925617211477200103226056243457302326579586449 := rfl
  have hBridge19 : (q11EdgeS003G000082E2LogP2 * (q11EdgeS003G000082E2LogY ^ 2)) = q11EdgeS003G000082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E2LogY ^ 2) 2 q11EdgeS003G000082E2LogP2 q11EdgeS003G000082E2LogP3 q11EdgeS003G000082E2LogP2_exact hBridge19
theorem q11EdgeS003G000082E2LogP4_exact : (q11EdgeS003G000082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082E2LogP4 := by
  have hBridge1 : q11EdgeS003G000082E2LogP4 = N3.frac (67908662154202279857784883364494441054247195903045964703986272133453141250335280853544641) (799766279187488578219625278436551243122996778990268385739836319235866691198544374969539894046401) := rfl
  have hBridge2 : q11EdgeS003G000082E2LogP3 = N3.frac (4206722661140694785307514738758918422390702154495204892093847201169) (845711656729840514035565410925617211477200103226056243457302326579586449) := rfl
  have hBridge3 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt4 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge8 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge10 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge9.trans hBridge8
  have hInt11 : (845711656729840514035565410925617211477200103226056243457302326579586449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (799766279187488578219625278436551243122996778990268385739836319235866691198544374969539894046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4206722661140694785307514738758918422390702154495204892093847201169 : Int) * (16142890231748286717489 : Int) * (799766279187488578219625278436551243122996778990268385739836319235866691198544374969539894046401 : Int) = (67908662154202279857784883364494441054247195903045964703986272133453141250335280853544641 : Int) * 845711656729840514035565410925617211477200103226056243457302326579586449 * 945672526591378155609649 := rfl
  have hBridge15 : (q11EdgeS003G000082E2LogP3 * (q11EdgeS003G000082E2LogY ^ 2)) = N3.frac (67908662154202279857784883364494441054247195903045964703986272133453141250335280853544641) (799766279187488578219625278436551243122996778990268385739836319235866691198544374969539894046401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (799766279187488578219625278436551243122996778990268385739836319235866691198544374969539894046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (799766279187488578219625278436551243122996778990268385739836319235866691198544374969539894046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67908662154202279857784883364494441054247195903045964703986272133453141250335280853544641 : Int) * 799766279187488578219625278436551243122996778990268385739836319235866691198544374969539894046401 = (67908662154202279857784883364494441054247195903045964703986272133453141250335280853544641 : Int) * 799766279187488578219625278436551243122996778990268385739836319235866691198544374969539894046401 := rfl
  have hBridge19 : (q11EdgeS003G000082E2LogP3 * (q11EdgeS003G000082E2LogY ^ 2)) = q11EdgeS003G000082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E2LogY ^ 2) 3 q11EdgeS003G000082E2LogP3 q11EdgeS003G000082E2LogP4 q11EdgeS003G000082E2LogP3_exact hBridge19
theorem q11EdgeS003G000082E2LogP5_exact : (q11EdgeS003G000082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082E2LogP5 := by
  have hBridge1 : q11EdgeS003G000082E2LogP5 = N3.frac (1096242078940166549006601170506273716863914667428894361568223793206261483314360054778136375451887900564216926449) (756316997921817858465790226644015150988749782772190135809432935066615287234592752453312768238248458274787134635649323249) := rfl
  have hBridge2 : q11EdgeS003G000082E2LogP4 = N3.frac (67908662154202279857784883364494441054247195903045964703986272133453141250335280853544641) (799766279187488578219625278436551243122996778990268385739836319235866691198544374969539894046401) := rfl
  have hBridge3 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt4 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge8 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge10 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge9.trans hBridge8
  have hInt11 : (799766279187488578219625278436551243122996778990268385739836319235866691198544374969539894046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (756316997921817858465790226644015150988749782772190135809432935066615287234592752453312768238248458274787134635649323249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67908662154202279857784883364494441054247195903045964703986272133453141250335280853544641 : Int) * (16142890231748286717489 : Int) * (756316997921817858465790226644015150988749782772190135809432935066615287234592752453312768238248458274787134635649323249 : Int) = (1096242078940166549006601170506273716863914667428894361568223793206261483314360054778136375451887900564216926449 : Int) * 799766279187488578219625278436551243122996778990268385739836319235866691198544374969539894046401 * 945672526591378155609649 := rfl
  have hBridge15 : (q11EdgeS003G000082E2LogP4 * (q11EdgeS003G000082E2LogY ^ 2)) = N3.frac (1096242078940166549006601170506273716863914667428894361568223793206261483314360054778136375451887900564216926449) (756316997921817858465790226644015150988749782772190135809432935066615287234592752453312768238248458274787134635649323249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (756316997921817858465790226644015150988749782772190135809432935066615287234592752453312768238248458274787134635649323249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (756316997921817858465790226644015150988749782772190135809432935066615287234592752453312768238248458274787134635649323249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1096242078940166549006601170506273716863914667428894361568223793206261483314360054778136375451887900564216926449 : Int) * 756316997921817858465790226644015150988749782772190135809432935066615287234592752453312768238248458274787134635649323249 = (1096242078940166549006601170506273716863914667428894361568223793206261483314360054778136375451887900564216926449 : Int) * 756316997921817858465790226644015150988749782772190135809432935066615287234592752453312768238248458274787134635649323249 := rfl
  have hBridge19 : (q11EdgeS003G000082E2LogP4 * (q11EdgeS003G000082E2LogY ^ 2)) = q11EdgeS003G000082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E2LogY ^ 2) 4 q11EdgeS003G000082E2LogP4 q11EdgeS003G000082E2LogP5 q11EdgeS003G000082E2LogP4_exact hBridge19
theorem q11EdgeS003G000082E2LogP6_exact : (q11EdgeS003G000082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082E2LogP6 := by
  have hBridge1 : q11EdgeS003G000082E2LogP6 = N3.frac (17696515547754648804295099232870001951845272801128566766295630176501549163573414174365317197354623299076878086299601134663254754966561) (715228206328731596014485709068146801063382472323198793360798402473504881791367612883832439977411054811411201253014618204404952827481199864429601) := rfl
  have hBridge2 : q11EdgeS003G000082E2LogP5 = N3.frac (1096242078940166549006601170506273716863914667428894361568223793206261483314360054778136375451887900564216926449) (756316997921817858465790226644015150988749782772190135809432935066615287234592752453312768238248458274787134635649323249) := rfl
  have hBridge3 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hInt4 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge8 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge10 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge9.trans hBridge8
  have hInt11 : (756316997921817858465790226644015150988749782772190135809432935066615287234592752453312768238248458274787134635649323249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (715228206328731596014485709068146801063382472323198793360798402473504881791367612883832439977411054811411201253014618204404952827481199864429601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1096242078940166549006601170506273716863914667428894361568223793206261483314360054778136375451887900564216926449 : Int) * (16142890231748286717489 : Int) * (715228206328731596014485709068146801063382472323198793360798402473504881791367612883832439977411054811411201253014618204404952827481199864429601 : Int) = (17696515547754648804295099232870001951845272801128566766295630176501549163573414174365317197354623299076878086299601134663254754966561 : Int) * 756316997921817858465790226644015150988749782772190135809432935066615287234592752453312768238248458274787134635649323249 * 945672526591378155609649 := rfl
  have hBridge15 : (q11EdgeS003G000082E2LogP5 * (q11EdgeS003G000082E2LogY ^ 2)) = N3.frac (17696515547754648804295099232870001951845272801128566766295630176501549163573414174365317197354623299076878086299601134663254754966561) (715228206328731596014485709068146801063382472323198793360798402473504881791367612883832439977411054811411201253014618204404952827481199864429601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (715228206328731596014485709068146801063382472323198793360798402473504881791367612883832439977411054811411201253014618204404952827481199864429601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (715228206328731596014485709068146801063382472323198793360798402473504881791367612883832439977411054811411201253014618204404952827481199864429601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17696515547754648804295099232870001951845272801128566766295630176501549163573414174365317197354623299076878086299601134663254754966561 : Int) * 715228206328731596014485709068146801063382472323198793360798402473504881791367612883832439977411054811411201253014618204404952827481199864429601 = (17696515547754648804295099232870001951845272801128566766295630176501549163573414174365317197354623299076878086299601134663254754966561 : Int) * 715228206328731596014485709068146801063382472323198793360798402473504881791367612883832439977411054811411201253014618204404952827481199864429601 := rfl
  have hBridge19 : (q11EdgeS003G000082E2LogP5 * (q11EdgeS003G000082E2LogY ^ 2)) = q11EdgeS003G000082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E2LogY ^ 2) 5 q11EdgeS003G000082E2LogP5 q11EdgeS003G000082E2LogP6 q11EdgeS003G000082E2LogP5_exact hBridge19
def q11EdgeS003G000082E2LogPositive : QI := ⟨((-1813208102239 : Rat) / 1099511627776), ((-1813208102223 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082E2LogPositive_exact : logPos q11EdgeS003G000082E2LogArgument q11EdgeS003G000082E2LogK = q11EdgeS003G000082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082E2LogArgument q11EdgeS003G000082E2LogK q11EdgeS003G000082E2LogDown q11EdgeS003G000082E2LogUp q11EdgeS003G000082E2LogY q11EdgeS003G000082E2LogH0 q11EdgeS003G000082E2LogP6 q11EdgeS003G000082E2LogPositive
    q11EdgeS003G000082E2LogDown_exact q11EdgeS003G000082E2LogUp_exact q11EdgeS003G000082E2LogY_exact q11EdgeS003G000082E2LogH0_exact q11EdgeS003G000082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082E2LogDown = N3.frac (422701139705) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G000082E2LogUp = N3.frac (845402279411) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G000082E2LogY = N3.frac (-127054674183) (972456953593) := rfl
  have hBridge7 : q11EdgeS003G000082E2LogH0 = N3.frac (292856076193664416787553559078202806935285914806158677502073389874960092475931298017983505586877764743749812384211991350348) (291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865) := rfl
  have hBridge8 : q11EdgeS003G000082E2LogP6 = N3.frac (17696515547754648804295099232870001951845272801128566766295630176501549163573414174365317197354623299076878086299601134663254754966561) (715228206328731596014485709068146801063382472323198793360798402473504881791367612883832439977411054811411201253014618204404952827481199864429601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (422701139705 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 422701139704 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (972456953593 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 972456953592 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-127054674183 : Int) * 1 < (0 : Int) * 972456953593 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127054674182 rfl
  have hBridge16 : q11EdgeS003G000082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G000082E2LogY) = N3.frac (127054674183) (972456953593) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-127054674183) (972456953593))
  have hInt18 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-127054674183 : Int) * (292856076193664416787553559078202806935285914806158677502073389874960092475931298017983505586877764743749812384211991350348 : Int) * (283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945 : Int) = (-37208733343297855283783332978343099452358804671645586371824106857517385659657000839167167977008914599764456898143432974220079343665684 : Int) * 972456953593 * 291182044199899875509329237257945833130668666367293202286631680000646885585318209694525415771725656435793046834724989450865 := rfl
  have hBridge22 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogH0) = N3.frac (-37208733343297855283783332978343099452358804671645586371824106857517385659657000839167167977008914599764456898143432974220079343665684) (283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-37208733343297855283783332978343099452358804671645586371824106857517385659657000839167167977008914599764456898143432974220079343665684 : Int) * (283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945 : Int) = (-74417466686595710567566665956686198904717609343291172743648213715034771319314001678334335954017829199528913796286865948440158687331368 : Int) * 1 * 283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogH0)) = N3.frac (-74417466686595710567566665956686198904717609343291172743648213715034771319314001678334335954017829199528913796286865948440158687331368) (283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (715228206328731596014485709068146801063382472323198793360798402473504881791367612883832439977411054811411201253014618204404952827481199864429601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (695528642650223970568011552939044532996205131939610535892575528579605673244246925430176231983101180097025681903743220026551640199933239311643574391072506393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127054674183 : Int) * (17696515547754648804295099232870001951845272801128566766295630176501549163573414174365317197354623299076878086299601134663254754966561 : Int) * (695528642650223970568011552939044532996205131939610535892575528579605673244246925430176231983101180097025681903743220026551640199933239311643574391072506393 : Int) = (2248425017094360681053304364015951341986275191376141805185453197932067111772576309924899327325338372772913309923608378287496940314601908914994663 : Int) * 972456953593 * 715228206328731596014485709068146801063382472323198793360798402473504881791367612883832439977411054811411201253014618204404952827481199864429601 := rfl
  have hBridge32 : ((-q11EdgeS003G000082E2LogY) * q11EdgeS003G000082E2LogP6) = N3.frac (2248425017094360681053304364015951341986275191376141805185453197932067111772576309924899327325338372772913309923608378287496940314601908914994663) (695528642650223970568011552939044532996205131939610535892575528579605673244246925430176231983101180097025681903743220026551640199933239311643574391072506393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (972456953593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-127054674183 : Int) * (-127054674183 : Int) * (945672526591378155609649 : Int) = (16142890231748286717489 : Int) * 972456953593 * 972456953593 := rfl
  have hBridge37 : (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) = N3.frac (16142890231748286717489) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G000082E2LogY ^ 2) = (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogY) := pow_two q11EdgeS003G000082E2LogY
  have hBridge39 : (q11EdgeS003G000082E2LogY ^ 2) = N3.frac (16142890231748286717489) (945672526591378155609649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 945672526591378155609649 - (16142890231748286717489 : Int) * 1) * (945672526591378155609649 : Int) = (929529636359629868892160 : Int) * 1 * 945672526591378155609649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G000082E2LogY ^ 2)) = N3.frac (929529636359629868892160) (945672526591378155609649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (695528642650223970568011552939044532996205131939610535892575528579605673244246925430176231983101180097025681903743220026551640199933239311643574391072506393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (945672526591378155609649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (683655777344715357173865823666514484876241961703610662188225389700030328915301937263305147986256500629916528497804408648115444269751016974835035904535429120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (929529636359629868892160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2248425017094360681053304364015951341986275191376141805185453197932067111772576309924899327325338372772913309923608378287496940314601908914994663 : Int) * 945672526591378155609649 * (683655777344715357173865823666514484876241961703610662188225389700030328915301937263305147986256500629916528497804408648115444269751016974835035904535429120 : Int) = (2248425017094360681053304364015951341986275191376141805185453197932067111772576309924899327325338372772913309923608378287496940314601908914994663 : Int) * 695528642650223970568011552939044532996205131939610535892575528579605673244246925430176231983101180097025681903743220026551640199933239311643574391072506393 * (929529636359629868892160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G000082E2LogY) * q11EdgeS003G000082E2LogP6) / ((1 : Rat) - (q11EdgeS003G000082E2LogY ^ 2))) = N3.frac (2248425017094360681053304364015951341986275191376141805185453197932067111772576309924899327325338372772913309923608378287496940314601908914994663) (683655777344715357173865823666514484876241961703610662188225389700030328915301937263305147986256500629916528497804408648115444269751016974835035904535429120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (683655777344715357173865823666514484876241961703610662188225389700030328915301937263305147986256500629916528497804408648115444269751016974835035904535429120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (341827888672357678586932911833257242438120980851805331094112694850015164457650968631652573993128250314958264248902204324057722134875508487417517952267714560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2248425017094360681053304364015951341986275191376141805185453197932067111772576309924899327325338372772913309923608378287496940314601908914994663 : Int) * (341827888672357678586932911833257242438120980851805331094112694850015164457650968631652573993128250314958264248902204324057722134875508487417517952267714560 : Int) = (2248425017094360681053304364015951341986275191376141805185453197932067111772576309924899327325338372772913309923608378287496940314601908914994663 : Int) * 1 * 683655777344715357173865823666514484876241961703610662188225389700030328915301937263305147986256500629916528497804408648115444269751016974835035904535429120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G000082E2LogY) * q11EdgeS003G000082E2LogP6) / ((1 : Rat) - (q11EdgeS003G000082E2LogY ^ 2)))) = N3.frac (2248425017094360681053304364015951341986275191376141805185453197932067111772576309924899327325338372772913309923608378287496940314601908914994663) (341827888672357678586932911833257242438120980851805331094112694850015164457650968631652573993128250314958264248902204324057722134875508487417517952267714560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G000082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G000082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G000082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G000082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((845402279411 : Int) * 549755813888 - (422701139705 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G000082E2LogUp - q11EdgeS003G000082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (845402279410 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (422701139705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (845402279410 : Int) = (1 : Int) * 1099511627776 * (422701139705 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G000082E2LogUp - q11EdgeS003G000082E2LogDown) / q11EdgeS003G000082E2LogDown) = N3.frac (1) (845402279410) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (341827888672357678586932911833257242438120980851805331094112694850015164457650968631652573993128250314958264248902204324057722134875508487417517952267714560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26320747427771541251193834211160807667735315525589010494246677503451167663239124584637248197470875274251786347165469732952444604385414153531148882324614021120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-74417466686595710567566665956686198904717609343291172743648213715034771319314001678334335954017829199528913796286865948440158687331368 : Int) * 341827888672357678586932911833257242438120980851805331094112694850015164457650968631652573993128250314958264248902204324057722134875508487417517952267714560 - (2248425017094360681053304364015951341986275191376141805185453197932067111772576309924899327325338372772913309923608378287496940314601908914994663 : Int) * 283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945) * (26320747427771541251193834211160807667735315525589010494246677503451167663239124584637248197470875274251786347165469732952444604385414153531148882324614021120 : Int) = (-6917324074972746797398135397675659289358146875843157238001230808765333528593981019881088999865241343174264030898272733466929414736525635164869659045352316539 : Int) * 283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945 * 341827888672357678586932911833257242438120980851805331094112694850015164457650968631652573993128250314958264248902204324057722134875508487417517952267714560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082E2LogY) * q11EdgeS003G000082E2LogP6) / ((1 : Rat) - (q11EdgeS003G000082E2LogY ^ 2))))) = N3.frac (-6917324074972746797398135397675659289358146875843157238001230808765333528593981019881088999865241343174264030898272733466929414736525635164869659045352316539) (26320747427771541251193834211160807667735315525589010494246677503451167663239124584637248197470875274251786347165469732952444604385414153531148882324614021120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G000082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26320747427771541251193834211160807667735315525589010494246677503451167663239124584637248197470875274251786347165469732952444604385414153531148882324614021120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2510142081048158764953025265804367796681911041792775201248805761666409269641792734588360614535415198731592783657595608992809734762708106377711189491712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6917324074972746797398135397675659289358146875843157238001230808765333528593981019881088999865241343174264030898272733466929414736525635164869659045352316539 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 26320747427771541251193834211160807667735315525589010494246677503451167663239124584637248197470875274251786347165469732952444604385414153531148882324614021120) * (2510142081048158764953025265804367796681911041792775201248805761666409269641792734588360614535415198731592783657595608992809734762708106377711189491712000000000000000000000 : Int) = (-4139483243422822945361005551873388360091098171111804441333752425798547523740158695506353769424018034226870794760434116384048781560439814742418870428316102945627081064884107 : Int) * 26320747427771541251193834211160807667735315525589010494246677503451167663239124584637248197470875274251786347165469732952444604385414153531148882324614021120 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082E2LogY) * q11EdgeS003G000082E2LogP6) / ((1 : Rat) - (q11EdgeS003G000082E2LogY ^ 2))))) + ((q11EdgeS003G000082E2LogK : Rat) * L2.hi)) = N3.frac (-4139483243422822945361005551873388360091098171111804441333752425798547523740158695506353769424018034226870794760434116384048781560439814742418870428316102945627081064884107) (2510142081048158764953025265804367796681911041792775201248805761666409269641792734588360614535415198731592783657595608992809734762708106377711189491712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (341827888672357678586932911833257242438120980851805331094112694850015164457650968631652573993128250314958264248902204324057722134875508487417517952267714560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26320747427771541251193834211160807667735315525589010494246677503451167663239124584637248197470875274251786347165469732952444604385414153531148882324614021120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-74417466686595710567566665956686198904717609343291172743648213715034771319314001678334335954017829199528913796286865948440158687331368 : Int) * 341827888672357678586932911833257242438120980851805331094112694850015164457650968631652573993128250314958264248902204324057722134875508487417517952267714560 + (2248425017094360681053304364015951341986275191376141805185453197932067111772576309924899327325338372772913309923608378287496940314601908914994663 : Int) * 283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945) * (26320747427771541251193834211160807667735315525589010494246677503451167663239124584637248197470875274251786347165469732952444604385414153531148882324614021120 : Int) = (-6917324074626489344765603852793450417299690369177270858529304970766773736112442684668112248136806846766161921491244083738693724480251106356420965072443138437 : Int) * 283162003643616908053422259314708317619258381194598045509075345122672694625621770887046944951284046962109460729908234607337239858707945 * 341827888672357678586932911833257242438120980851805331094112694850015164457650968631652573993128250314958264248902204324057722134875508487417517952267714560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082E2LogY) * q11EdgeS003G000082E2LogP6) / ((1 : Rat) - (q11EdgeS003G000082E2LogY ^ 2))))) = N3.frac (-6917324074626489344765603852793450417299690369177270858529304970766773736112442684668112248136806846766161921491244083738693724480251106356420965072443138437) (26320747427771541251193834211160807667735315525589010494246677503451167663239124584637248197470875274251786347165469732952444604385414153531148882324614021120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26320747427771541251193834211160807667735315525589010494246677503451167663239124584637248197470875274251786347165469732952444604385414153531148882324614021120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (845402279410 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5264149485554308250238766842232161533547063105117802098849335500690233532647824916927449639494175054850357269433093946590488920877082830706229776464922804224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6917324074626489344765603852793450417299690369177270858529304970766773736112442684668112248136806846766161921491244083738693724480251106356420965072443138437 : Int) * 845402279410 + (1 : Int) * 26320747427771541251193834211160807667735315525589010494246677503451167663239124584637248197470875274251786347165469732952444604385414153531148882324614021120) * (5264149485554308250238766842232161533547063105117802098849335500690233532647824916927449639494175054850357269433093946590488920877082830706229776464922804224 : Int) = (-1383464814919071070642110633167370594821806343424170227631596930064640516036559360196192738422878955075690100548315820728502125853645823975483574597385950081 : Int) * 26320747427771541251193834211160807667735315525589010494246677503451167663239124584637248197470875274251786347165469732952444604385414153531148882324614021120 * 845402279410 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082E2LogY) * q11EdgeS003G000082E2LogP6) / ((1 : Rat) - (q11EdgeS003G000082E2LogY ^ 2))))) + ((q11EdgeS003G000082E2LogUp - q11EdgeS003G000082E2LogDown) / q11EdgeS003G000082E2LogDown)) = N3.frac (-1383464814919071070642110633167370594821806343424170227631596930064640516036559360196192738422878955075690100548315820728502125853645823975483574597385950081) (5264149485554308250238766842232161533547063105117802098849335500690233532647824916927449639494175054850357269433093946590488920877082830706229776464922804224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G000082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5264149485554308250238766842232161533547063105117802098849335500690233532647824916927449639494175054850357269433093946590488920877082830706229776464922804224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2510142081048158764953025265804367796681911041792775201248805761666409269641792734588360614535415198731592783657595608992809734762708106377711189491712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1383464814919071070642110633167370594821806343424170227631596930064640516036559360196192738422878955075690100548315820728502125853645823975483574597385950081 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 5264149485554308250238766842232161533547063105117802098849335500690233532647824916927449639494175054850357269433093946590488920877082830706229776464922804224) * (2510142081048158764953025265804367796681911041792775201248805761666409269641792734588360614535415198731592783657595608992809734762708106377711189491712000000000000000000000 : Int) = (-4139483243386832092600669274226908810897572587163227732046231369671637412370102774532859464473559048233953922301820207580783938748604768474589292480013510244567520502306933 : Int) * 5264149485554308250238766842232161533547063105117802098849335500690233532647824916927449639494175054850357269433093946590488920877082830706229776464922804224 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082E2LogY) * q11EdgeS003G000082E2LogP6) / ((1 : Rat) - (q11EdgeS003G000082E2LogY ^ 2))))) + ((q11EdgeS003G000082E2LogUp - q11EdgeS003G000082E2LogDown) / q11EdgeS003G000082E2LogDown)) + ((q11EdgeS003G000082E2LogK : Rat) * L2.lo)) = N3.frac (-4139483243386832092600669274226908810897572587163227732046231369671637412370102774532859464473559048233953922301820207580783938748604768474589292480013510244567520502306933) (2510142081048158764953025265804367796681911041792775201248805761666409269641792734588360614535415198731592783657595608992809734762708106377711189491712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2510142081048158764953025265804367796681911041792775201248805761666409269641792734588360614535415198731592783657595608992809734762708106377711189491712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1813208102239 : Int) * 2510142081048158764953025265804367796681911041792775201248805761666409269641792734588360614535415198731592783657595608992809734762708106377711189491712000000000000000000000 ≤ (-4139483243422822945361005551873388360091098171111804441333752425798547523740158695506353769424018034226870794760434116384048781560439814742418870428316102945627081064884107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281979682727083894473832398399135462340657978027971796329241516637148647987795170016544384862001963656500093722314390586278519514184046445365866723947677281768039637843968 rfl
  have hInt115 : (-4139483243422822945361005551873388360091098171111804441333752425798547523740158695506353769424018034226870794760434116384048781560439814742418870428316102945627081064884107 : Int) * 1099511627776 < ((-1813208102239 : Int)+1) * 2510142081048158764953025265804367796681911041792775201248805761666409269641792734588360614535415198731592783657595608992809734762708106377711189491712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228162398321074870479192867405232334341253063764803404919564245029260621653997564571816229673413235075092689935281218406531215248524059932345322767764322718231960362156031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082E2LogY) * q11EdgeS003G000082E2LogP6) / ((1 : Rat) - (q11EdgeS003G000082E2LogY ^ 2))))) + ((q11EdgeS003G000082E2LogK : Rat) * L2.hi))) = N3.frac (-1813208102239) 1099511627776 := root129_rdn_cert (-1813208102239 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2510142081048158764953025265804367796681911041792775201248805761666409269641792734588360614535415198731592783657595608992809734762708106377711189491712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1813208102223 : Int)-1) * 2510142081048158764953025265804367796681911041792775201248805761666409269641792734588360614535415198731592783657595608992809734762708106377711189491712000000000000000000000 < (-4139483243386832092600669274226908810897572587163227732046231369671637412370102774532859464473559048233953922301820207580783938748604768474589292480013510244567520502306933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2202209570568385864403864821001601359712507458260157403570749681364640777074445937936029894229188025908170399850123718967657097619135363276956101291401671368250933999828991 rfl
  have hInt119 : (-4139483243386832092600669274226908810897572587163227732046231369671637412370102774532859464473559048233953922301820207580783938748604768474589292480013510244567520502306933 : Int) * 1099511627776 ≤ (-1813208102223 : Int) * 2510142081048158764953025265804367796681911041792775201248805761666409269641792734588360614535415198731592783657595608992809734762708106377711189491712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307932510479772900549160444802766436969403583532617797678056080301768492567346796652330720306227172823422383807471890025152637143572743100755088200310328631749066000171008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082E2LogY) * q11EdgeS003G000082E2LogP6) / ((1 : Rat) - (q11EdgeS003G000082E2LogY ^ 2))))) + ((q11EdgeS003G000082E2LogUp - q11EdgeS003G000082E2LogDown) / q11EdgeS003G000082E2LogDown)) + ((q11EdgeS003G000082E2LogK : Rat) * L2.lo))) = N3.frac (-1813208102223) 1099511627776 := root129_rup_cert (-1813208102223 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G000082E2LogPositive.lo = N3.frac (-1813208102239) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G000082E2LogPositive.hi = N3.frac (-1813208102223) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1813208102239 : Int) * 1099511627776 = (-1813208102239 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082E2LogY) * q11EdgeS003G000082E2LogP6) / ((1 : Rat) - (q11EdgeS003G000082E2LogY ^ 2))))) + ((q11EdgeS003G000082E2LogK : Rat) * L2.hi))) = q11EdgeS003G000082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1813208102223 : Int) * 1099511627776 = (-1813208102223 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G000082E2LogY * q11EdgeS003G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082E2LogY) * q11EdgeS003G000082E2LogP6) / ((1 : Rat) - (q11EdgeS003G000082E2LogY ^ 2))))) + ((q11EdgeS003G000082E2LogUp - q11EdgeS003G000082E2LogDown) / q11EdgeS003G000082E2LogDown)) + ((q11EdgeS003G000082E2LogK : Rat) * L2.lo))) = q11EdgeS003G000082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G000082E2LogValue : QI := ⟨((-1813208102239 : Rat) / 1099511627776), ((-1813208102223 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082E2LogValue_exact : logI q11EdgeS003G000082E2LogArgument = q11EdgeS003G000082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082E2LogArgument q11EdgeS003G000082E2LogK q11EdgeS003G000082E2LogPositive q11EdgeS003G000082E2LogValue q11EdgeS003G000082E2LogK_exact q11EdgeS003G000082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082E2LogArgument = N3.frac (4888477075415311123283882683174668048198401) (25431383460590469848806464288075360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt7 : (0 : Int) * 25431383460590469848806464288075360025000000 < (4888477075415311123283882683174668048198401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4888477075415311123283882683174668048198400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082E2LogPositive.lo = N3.frac (-1813208102239) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G000082E2LogPositive.hi = N3.frac (-1813208102223) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G000082E2LogValue.lo = N3.frac (-1813208102239) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G000082E2LogValue.hi = N3.frac (-1813208102223) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1813208102239 : Int) * 1099511627776 = (-1813208102239 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G000082E2LogPositive.lo = q11EdgeS003G000082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1813208102223 : Int) * 1099511627776 = (-1813208102223 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G000082E2LogPositive.hi = q11EdgeS003G000082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082E2AtanMagnitude : Rat := ((1939640647215878002049 : Rat) / 1061259268550000000000)
def q11EdgeS003G000082E2AtanReduced : Rat := ((1061259268550000000000 : Rat) / 1939640647215878002049)
def q11EdgeS003G000082E2AtanRatio : Rat := ((182877889884121997951 : Rat) / 4940540562981756004098)
def q11EdgeS003G000082E2AtanDown : Rat := ((40699264347 : Rat) / 1099511627776)
def q11EdgeS003G000082E2AtanUp : Rat := ((10174816087 : Rat) / 274877906944)
def q11EdgeS003G000082E2AtanIndex : Nat := 2
theorem q11EdgeS003G000082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082E2AtanArgument = q11EdgeS003G000082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082E2AtanArgument = N3.frac (1939640647215878002049) (1061259268550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (0 : Int) * 1061259268550000000000 ≤ (1939640647215878002049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1939640647215878002049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082E2AtanMagnitude = N3.frac (1939640647215878002049) (1061259268550000000000) := rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1939640647215878002049 : Int) * 1061259268550000000000 = (1939640647215878002049 : Int) * 1061259268550000000000 := rfl
  have hBridge11 : q11EdgeS003G000082E2AtanArgument = q11EdgeS003G000082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082E2AtanMagnitude = q11EdgeS003G000082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G000082E2AtanMagnitude = N3.frac (1939640647215878002049) (1061259268550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (1 : Int) * 1061259268550000000000 < (1939640647215878002049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 878381378665878002048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1939640647215878002049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1939640647215878002049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1061259268550000000000 * (1939640647215878002049 : Int) = (1061259268550000000000 : Int) * 1 * (1939640647215878002049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082E2AtanMagnitude) = N3.frac (1061259268550000000000) (1939640647215878002049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082E2AtanReduced = N3.frac (1061259268550000000000) (1939640647215878002049) := rfl
  have hInt14 : (1939640647215878002049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1939640647215878002049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1061259268550000000000 : Int) * 1939640647215878002049 = (1061259268550000000000 : Int) * 1939640647215878002049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082E2AtanMagnitude) = q11EdgeS003G000082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082E2AtanIndex_exact : atIdx q11EdgeS003G000082E2AtanReduced = q11EdgeS003G000082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G000082E2AtanReduced = N3.frac (1061259268550000000000) (1939640647215878002049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1939640647215878002049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1939640647215878002048 rfl
  have hInt12 : (1 : Int) * 1939640647215878002049 ≤ (1061259268550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6550433501184121997951 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G000082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1939640647215878002049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1939640647215878002048 rfl
  have hInt24 : (3 : Int) * 1939640647215878002049 ≤ (1061259268550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2671152206752365993853 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G000082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1939640647215878002049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1939640647215878002048 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1061259268550000000000 : Int) * 8 < (5 : Int) * 1939640647215878002049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1208129087679390010244 rfl
  have hBridge37 : q11EdgeS003G000082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G000082E2AtanIndex]
theorem q11EdgeS003G000082E2AtanRatio_exact : (q11EdgeS003G000082E2AtanReduced - (q11EdgeS003G000082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082E2AtanReduced * ((q11EdgeS003G000082E2AtanIndex : Rat) / 4)) = q11EdgeS003G000082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G000082E2AtanReduced = N3.frac (1061259268550000000000) (1939640647215878002049) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G000082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G000082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G000082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1939640647215878002049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3879281294431756004098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1061259268550000000000 : Int) * 2 - (1 : Int) * 1939640647215878002049) * (3879281294431756004098 : Int) = (182877889884121997951 : Int) * 1939640647215878002049 * 2 := rfl
  have hBridge16 : (q11EdgeS003G000082E2AtanReduced - ((q11EdgeS003G000082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (182877889884121997951) (3879281294431756004098) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1939640647215878002049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1939640647215878002049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061259268550000000000 : Int) * (1 : Int) * (1939640647215878002049 : Int) = (530629634275000000000 : Int) * 1939640647215878002049 * 2 := rfl
  have hBridge22 : (q11EdgeS003G000082E2AtanReduced * ((q11EdgeS003G000082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (530629634275000000000) (1939640647215878002049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1939640647215878002049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1939640647215878002049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1939640647215878002049 + (530629634275000000000 : Int) * 1) * (1939640647215878002049 : Int) = (2470270281490878002049 : Int) * 1 * 1939640647215878002049 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082E2AtanReduced * ((q11EdgeS003G000082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2470270281490878002049) (1939640647215878002049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3879281294431756004098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1939640647215878002049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4940540562981756004098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2470270281490878002049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (182877889884121997951 : Int) * 1939640647215878002049 * (4940540562981756004098 : Int) = (182877889884121997951 : Int) * 3879281294431756004098 * (2470270281490878002049 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082E2AtanReduced - ((q11EdgeS003G000082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082E2AtanReduced * ((q11EdgeS003G000082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (182877889884121997951) (4940540562981756004098) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082E2AtanRatio = N3.frac (182877889884121997951) (4940540562981756004098) := rfl
  have hInt35 : (4940540562981756004098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4940540562981756004098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (182877889884121997951 : Int) * 4940540562981756004098 = (182877889884121997951 : Int) * 4940540562981756004098 := rfl
  have hBridge38 : ((q11EdgeS003G000082E2AtanReduced - ((q11EdgeS003G000082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082E2AtanReduced * ((q11EdgeS003G000082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082E2AtanDown_exact : rdn q11EdgeS003G000082E2AtanRatio = q11EdgeS003G000082E2AtanDown := by
  have hBridge1 : q11EdgeS003G000082E2AtanRatio = N3.frac (182877889884121997951) (4940540562981756004098) := rfl
  have hInt2 : 0 < (4940540562981756004098 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40699264347 : Int) * 4940540562981756004098 ≤ (182877889884121997951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 860371834634429392970 rfl
  have hInt4 : (182877889884121997951 : Int) * 1099511627776 < ((40699264347 : Int)+1) * 4940540562981756004098 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4080168728347326611127 rfl
  have hBridge5 : (rdn q11EdgeS003G000082E2AtanRatio) = N3.frac (40699264347) 1099511627776 := root129_rdn_cert (40699264347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40699264347 : Int) * 1099511627776 = (40699264347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082E2AtanRatio) = q11EdgeS003G000082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082E2AtanUp_exact : rup q11EdgeS003G000082E2AtanRatio = q11EdgeS003G000082E2AtanUp := by
  have hBridge1 : q11EdgeS003G000082E2AtanRatio = N3.frac (182877889884121997951) (4940540562981756004098) := rfl
  have hInt2 : 0 < (4940540562981756004098 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40699264348 : Int)-1) * 4940540562981756004098 < (182877889884121997951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 860371834634429392969 rfl
  have hInt4 : (182877889884121997951 : Int) * 1099511627776 ≤ (40699264348 : Int) * 4940540562981756004098 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4080168728347326611128 rfl
  have hBridge5 : (rup q11EdgeS003G000082E2AtanRatio) = N3.frac (40699264348) 1099511627776 := root129_rup_cert (40699264348 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082E2AtanUp = N3.frac (10174816087) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40699264348 : Int) * 274877906944 = (10174816087 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082E2AtanRatio) = q11EdgeS003G000082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082E2AtanH0 : Rat := ((141958931158763294531701031188632570955843714543988172396988943972458048947297997088821325256603283790575771615725851116771 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G000082E2AtanH1 : Rat := ((117382801659857452033239928648277247777106318884282862230574389284135535576143715412582324266227503 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G000082E2AtanH2 : Rat := ((19416316797104790150809377963529956196615479763803572215668075313419416851 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G000082E2AtanH3 : Rat := ((16059404707224546080427398616866944251813795404951 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G000082E2AtanH4 : Rat := ((13283276144695438053740255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G000082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082E2AtanP1 : Rat := ((1656430118386985336409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G000082E2AtanP2 : Rat := ((2743760737099522257054216783119586901015281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G000082E2AtanP3 : Rat := ((4544847922579323801868207066019666793727543355999666301434665929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G000082E2AtanP4 : Rat := ((7528222982448913691735867259269099431580087927809383036356710966216484615868595508961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G000082E2AtanP5 : Rat := ((12469975286061477938798816396756461679705559239700162829588658836613105296794468064395820860171619159061049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G000082E2AtanP6 : Rat := ((20655642639373595238507337271141432514046982236237904050877601829093233206093538877112548159351360434801767954017251727833433041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G000082E2AtanH6_exact : hsum (-q11EdgeS003G000082E2AtanDown ^ 2) 6 0 = q11EdgeS003G000082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40699264347 : Int) * (40699264347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2AtanDown ^ 2) = (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) := pow_two q11EdgeS003G000082E2AtanDown
  have hBridge8 : (q11EdgeS003G000082E2AtanDown ^ 2) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E2AtanDown ^ 2)) = N3.frac (-1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082E2AtanH5_exact : hsum (-q11EdgeS003G000082E2AtanDown ^ 2) 5 1 = q11EdgeS003G000082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40699264347 : Int) * (40699264347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2AtanDown ^ 2) = (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) := pow_two q11EdgeS003G000082E2AtanDown
  have hBridge8 : (q11EdgeS003G000082E2AtanDown ^ 2) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E2AtanDown ^ 2)) = N3.frac (-1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1656430118386985336409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH6)) = q11EdgeS003G000082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082E2AtanDown ^ 2) 5 0 q11EdgeS003G000082E2AtanH6 q11EdgeS003G000082E2AtanH5 q11EdgeS003G000082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e81b31f276344da6 : q11EdgeS003G000082E2AtanH4 = N3.frac (13283276144695438053740255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanH4_exact : hsum (-q11EdgeS003G000082E2AtanDown ^ 2) 4 2 = q11EdgeS003G000082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40699264347 : Int) * (40699264347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2AtanDown ^ 2) = (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) := pow_two q11EdgeS003G000082E2AtanDown
  have hBridge8 : (q11EdgeS003G000082E2AtanDown ^ 2) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E2AtanDown ^ 2)) = N3.frac (-1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E2AtanH4 = N3.frac (13283276144695438053740255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e81b31f276344da6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1656430118386985336409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1656430118386985336409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH5) = N3.frac (-1656430118386985336409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1656430118386985336409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283276144695438053740255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH5)) = N3.frac (13283276144695438053740255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283276144695438053740255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283276144695438053740255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH5)) = q11EdgeS003G000082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082E2AtanDown ^ 2) 4 1 q11EdgeS003G000082E2AtanH5 q11EdgeS003G000082E2AtanH4 q11EdgeS003G000082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3a60aeaf87f74616 : q11EdgeS003G000082E2AtanH3 = N3.frac (16059404707224546080427398616866944251813795404951) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanH3_exact : hsum (-q11EdgeS003G000082E2AtanDown ^ 2) 3 3 = q11EdgeS003G000082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40699264347 : Int) * (40699264347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2AtanDown ^ 2) = (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) := pow_two q11EdgeS003G000082E2AtanDown
  have hBridge8 : (q11EdgeS003G000082E2AtanDown ^ 2) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E2AtanDown ^ 2)) = N3.frac (-1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E2AtanH3 = N3.frac (16059404707224546080427398616866944251813795404951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a60aeaf87f74616
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082E2AtanH4 = N3.frac (13283276144695438053740255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e81b31f276344da6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1656430118386985336409 : Int) * (13283276144695438053740255 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2444757630769431401876363287452709200208938255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH4) = N3.frac (-2444757630769431401876363287452709200208938255) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2444757630769431401876363287452709200208938255 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16059404707224546080427398616866944251813795404951 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH4)) = N3.frac (16059404707224546080427398616866944251813795404951) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16059404707224546080427398616866944251813795404951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16059404707224546080427398616866944251813795404951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH4)) = q11EdgeS003G000082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082E2AtanDown ^ 2) 3 2 q11EdgeS003G000082E2AtanH4 q11EdgeS003G000082E2AtanH3 q11EdgeS003G000082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_620999aa469376c5 : q11EdgeS003G000082E2AtanH2 = N3.frac (19416316797104790150809377963529956196615479763803572215668075313419416851) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanH2_exact : hsum (-q11EdgeS003G000082E2AtanDown ^ 2) 2 4 = q11EdgeS003G000082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40699264347 : Int) * (40699264347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2AtanDown ^ 2) = (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) := pow_two q11EdgeS003G000082E2AtanDown
  have hBridge8 : (q11EdgeS003G000082E2AtanDown ^ 2) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E2AtanDown ^ 2)) = N3.frac (-1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E2AtanH2 = N3.frac (19416316797104790150809377963529956196615479763803572215668075313419416851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_620999aa469376c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082E2AtanH3 = N3.frac (16059404707224546080427398616866944251813795404951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a60aeaf87f74616
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1656430118386985336409 : Int) * (16059404707224546080427398616866944251813795404951 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-3800183091487494921378908928429495497368620365647264733918580159880137 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH3) = N3.frac (-3800183091487494921378908928429495497368620365647264733918580159880137) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-3800183091487494921378908928429495497368620365647264733918580159880137 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19416316797104790150809377963529956196615479763803572215668075313419416851 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH3)) = N3.frac (19416316797104790150809377963529956196615479763803572215668075313419416851) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19416316797104790150809377963529956196615479763803572215668075313419416851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19416316797104790150809377963529956196615479763803572215668075313419416851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH3)) = q11EdgeS003G000082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082E2AtanDown ^ 2) 2 3 q11EdgeS003G000082E2AtanH3 q11EdgeS003G000082E2AtanH2 q11EdgeS003G000082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8e0dd5ccd45513ca : q11EdgeS003G000082E2AtanH1 = N3.frac (117382801659857452033239928648277247777106318884282862230574389284135535576143715412582324266227503) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanH1_exact : hsum (-q11EdgeS003G000082E2AtanDown ^ 2) 1 5 = q11EdgeS003G000082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40699264347 : Int) * (40699264347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2AtanDown ^ 2) = (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) := pow_two q11EdgeS003G000082E2AtanDown
  have hBridge8 : (q11EdgeS003G000082E2AtanDown ^ 2) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E2AtanDown ^ 2)) = N3.frac (-1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E2AtanH1 = N3.frac (117382801659857452033239928648277247777106318884282862230574389284135535576143715412582324266227503) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e0dd5ccd45513ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082E2AtanH2 = N3.frac (19416316797104790150809377963529956196615479763803572215668075313419416851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_620999aa469376c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1656430118386985336409 : Int) * (19416316797104790150809377963529956196615479763803572215668075313419416851 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-32161771930867499495421730349372842014143281777680038837633048695516447263838279560196838428059 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH2) = N3.frac (-32161771930867499495421730349372842014143281777680038837633048695516447263838279560196838428059) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-32161771930867499495421730349372842014143281777680038837633048695516447263838279560196838428059 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117382801659857452033239928648277247777106318884282862230574389284135535576143715412582324266227503 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH2)) = N3.frac (117382801659857452033239928648277247777106318884282862230574389284135535576143715412582324266227503) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117382801659857452033239928648277247777106318884282862230574389284135535576143715412582324266227503 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117382801659857452033239928648277247777106318884282862230574389284135535576143715412582324266227503 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH2)) = q11EdgeS003G000082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082E2AtanDown ^ 2) 1 4 q11EdgeS003G000082E2AtanH2 q11EdgeS003G000082E2AtanH1 q11EdgeS003G000082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_88e72c92203b8e81 : q11EdgeS003G000082E2AtanH0 = N3.frac (141958931158763294531701031188632570955843714543988172396988943972458048947297997088821325256603283790575771615725851116771) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanH0_exact : hsum (-q11EdgeS003G000082E2AtanDown ^ 2) 0 6 = q11EdgeS003G000082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40699264347 : Int) * (40699264347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082E2AtanDown ^ 2) = (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) := pow_two q11EdgeS003G000082E2AtanDown
  have hBridge8 : (q11EdgeS003G000082E2AtanDown ^ 2) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082E2AtanDown ^ 2)) = N3.frac (-1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082E2AtanH0 = N3.frac (141958931158763294531701031188632570955843714543988172396988943972458048947297997088821325256603283790575771615725851116771) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_88e72c92203b8e81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082E2AtanH1 = N3.frac (117382801659857452033239928648277247777106318884282862230574389284135535576143715412582324266227503) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e0dd5ccd45513ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1656430118386985336409 : Int) * (117382801659857452033239928648277247777106318884282862230574389284135535576143715412582324266227503 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-64812136016677899374523271533082132290104061619120808697320637277570263628268615809169173804296938398902842775261018909 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH1) = N3.frac (-64812136016677899374523271533082132290104061619120808697320637277570263628268615809169173804296938398902842775261018909) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-64812136016677899374523271533082132290104061619120808697320637277570263628268615809169173804296938398902842775261018909 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141958931158763294531701031188632570955843714543988172396988943972458048947297997088821325256603283790575771615725851116771 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH1)) = N3.frac (141958931158763294531701031188632570955843714543988172396988943972458048947297997088821325256603283790575771615725851116771) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141958931158763294531701031188632570955843714543988172396988943972458048947297997088821325256603283790575771615725851116771 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141958931158763294531701031188632570955843714543988172396988943972458048947297997088821325256603283790575771615725851116771 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082E2AtanDown ^ 2)) * q11EdgeS003G000082E2AtanH1)) = q11EdgeS003G000082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082E2AtanDown ^ 2) 0 5 q11EdgeS003G000082E2AtanH1 q11EdgeS003G000082E2AtanH0 q11EdgeS003G000082E2AtanH1_exact hBridge33
theorem q11EdgeS003G000082E2AtanP0_exact : (q11EdgeS003G000082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G000082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3900957438c5e4cc : q11EdgeS003G000082E2AtanP1 = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanP1_exact : (q11EdgeS003G000082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G000082E2AtanP1 = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3900957438c5e4cc
  have hBridge2 : q11EdgeS003G000082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40699264347 : Int) * (40699264347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E2AtanDown ^ 2) = (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) := pow_two q11EdgeS003G000082E2AtanDown
  have hBridge10 : (q11EdgeS003G000082E2AtanDown ^ 2) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1656430118386985336409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E2AtanP0 * (q11EdgeS003G000082E2AtanDown ^ 2)) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1656430118386985336409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1656430118386985336409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082E2AtanP0 * (q11EdgeS003G000082E2AtanDown ^ 2)) = q11EdgeS003G000082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E2AtanDown ^ 2) 0 q11EdgeS003G000082E2AtanP0 q11EdgeS003G000082E2AtanP1 q11EdgeS003G000082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5eb9ddf8dc0726c8 : q11EdgeS003G000082E2AtanP2 = N3.frac (2743760737099522257054216783119586901015281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanP2_exact : (q11EdgeS003G000082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G000082E2AtanP2 = N3.frac (2743760737099522257054216783119586901015281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eb9ddf8dc0726c8
  have hBridge2 : q11EdgeS003G000082E2AtanP1 = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3900957438c5e4cc
  have hBridge3 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40699264347 : Int) * (40699264347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E2AtanDown ^ 2) = (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) := pow_two q11EdgeS003G000082E2AtanDown
  have hBridge10 : (q11EdgeS003G000082E2AtanDown ^ 2) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1656430118386985336409 : Int) * (1656430118386985336409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2743760737099522257054216783119586901015281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E2AtanP1 * (q11EdgeS003G000082E2AtanDown ^ 2)) = N3.frac (2743760737099522257054216783119586901015281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2743760737099522257054216783119586901015281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2743760737099522257054216783119586901015281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082E2AtanP1 * (q11EdgeS003G000082E2AtanDown ^ 2)) = q11EdgeS003G000082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E2AtanDown ^ 2) 1 q11EdgeS003G000082E2AtanP1 q11EdgeS003G000082E2AtanP2 q11EdgeS003G000082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5350c4e08c789419 : q11EdgeS003G000082E2AtanP3 = N3.frac (4544847922579323801868207066019666793727543355999666301434665929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanP3_exact : (q11EdgeS003G000082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G000082E2AtanP3 = N3.frac (4544847922579323801868207066019666793727543355999666301434665929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5350c4e08c789419
  have hBridge2 : q11EdgeS003G000082E2AtanP2 = N3.frac (2743760737099522257054216783119586901015281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eb9ddf8dc0726c8
  have hBridge3 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40699264347 : Int) * (40699264347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E2AtanDown ^ 2) = (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) := pow_two q11EdgeS003G000082E2AtanDown
  have hBridge10 : (q11EdgeS003G000082E2AtanDown ^ 2) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2743760737099522257054216783119586901015281 : Int) * (1656430118386985336409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4544847922579323801868207066019666793727543355999666301434665929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E2AtanP2 * (q11EdgeS003G000082E2AtanDown ^ 2)) = N3.frac (4544847922579323801868207066019666793727543355999666301434665929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4544847922579323801868207066019666793727543355999666301434665929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4544847922579323801868207066019666793727543355999666301434665929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082E2AtanP2 * (q11EdgeS003G000082E2AtanDown ^ 2)) = q11EdgeS003G000082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E2AtanDown ^ 2) 2 q11EdgeS003G000082E2AtanP2 q11EdgeS003G000082E2AtanP3 q11EdgeS003G000082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0d5bffffc5888339 : q11EdgeS003G000082E2AtanP4 = N3.frac (7528222982448913691735867259269099431580087927809383036356710966216484615868595508961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanP4_exact : (q11EdgeS003G000082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G000082E2AtanP4 = N3.frac (7528222982448913691735867259269099431580087927809383036356710966216484615868595508961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d5bffffc5888339
  have hBridge2 : q11EdgeS003G000082E2AtanP3 = N3.frac (4544847922579323801868207066019666793727543355999666301434665929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5350c4e08c789419
  have hBridge3 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40699264347 : Int) * (40699264347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E2AtanDown ^ 2) = (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) := pow_two q11EdgeS003G000082E2AtanDown
  have hBridge10 : (q11EdgeS003G000082E2AtanDown ^ 2) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4544847922579323801868207066019666793727543355999666301434665929 : Int) * (1656430118386985336409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7528222982448913691735867259269099431580087927809383036356710966216484615868595508961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E2AtanP3 * (q11EdgeS003G000082E2AtanDown ^ 2)) = N3.frac (7528222982448913691735867259269099431580087927809383036356710966216484615868595508961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7528222982448913691735867259269099431580087927809383036356710966216484615868595508961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7528222982448913691735867259269099431580087927809383036356710966216484615868595508961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082E2AtanP3 * (q11EdgeS003G000082E2AtanDown ^ 2)) = q11EdgeS003G000082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E2AtanDown ^ 2) 3 q11EdgeS003G000082E2AtanP3 q11EdgeS003G000082E2AtanP4 q11EdgeS003G000082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3197e115a5ad9962 : q11EdgeS003G000082E2AtanP5 = N3.frac (12469975286061477938798816396756461679705559239700162829588658836613105296794468064395820860171619159061049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanP5_exact : (q11EdgeS003G000082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G000082E2AtanP5 = N3.frac (12469975286061477938798816396756461679705559239700162829588658836613105296794468064395820860171619159061049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3197e115a5ad9962
  have hBridge2 : q11EdgeS003G000082E2AtanP4 = N3.frac (7528222982448913691735867259269099431580087927809383036356710966216484615868595508961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d5bffffc5888339
  have hBridge3 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40699264347 : Int) * (40699264347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E2AtanDown ^ 2) = (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) := pow_two q11EdgeS003G000082E2AtanDown
  have hBridge10 : (q11EdgeS003G000082E2AtanDown ^ 2) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7528222982448913691735867259269099431580087927809383036356710966216484615868595508961 : Int) * (1656430118386985336409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (12469975286061477938798816396756461679705559239700162829588658836613105296794468064395820860171619159061049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E2AtanP4 * (q11EdgeS003G000082E2AtanDown ^ 2)) = N3.frac (12469975286061477938798816396756461679705559239700162829588658836613105296794468064395820860171619159061049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12469975286061477938798816396756461679705559239700162829588658836613105296794468064395820860171619159061049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (12469975286061477938798816396756461679705559239700162829588658836613105296794468064395820860171619159061049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082E2AtanP4 * (q11EdgeS003G000082E2AtanDown ^ 2)) = q11EdgeS003G000082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E2AtanDown ^ 2) 4 q11EdgeS003G000082E2AtanP4 q11EdgeS003G000082E2AtanP5 q11EdgeS003G000082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b95e3e5d3106aea8 : q11EdgeS003G000082E2AtanP6 = N3.frac (20655642639373595238507337271141432514046982236237904050877601829093233206093538877112548159351360434801767954017251727833433041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanP6_exact : (q11EdgeS003G000082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G000082E2AtanP6 = N3.frac (20655642639373595238507337271141432514046982236237904050877601829093233206093538877112548159351360434801767954017251727833433041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b95e3e5d3106aea8
  have hBridge2 : q11EdgeS003G000082E2AtanP5 = N3.frac (12469975286061477938798816396756461679705559239700162829588658836613105296794468064395820860171619159061049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3197e115a5ad9962
  have hBridge3 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40699264347 : Int) * (40699264347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656430118386985336409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082E2AtanDown ^ 2) = (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanDown) := pow_two q11EdgeS003G000082E2AtanDown
  have hBridge10 : (q11EdgeS003G000082E2AtanDown ^ 2) = N3.frac (1656430118386985336409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12469975286061477938798816396756461679705559239700162829588658836613105296794468064395820860171619159061049 : Int) * (1656430118386985336409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20655642639373595238507337271141432514046982236237904050877601829093233206093538877112548159351360434801767954017251727833433041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082E2AtanP5 * (q11EdgeS003G000082E2AtanDown ^ 2)) = N3.frac (20655642639373595238507337271141432514046982236237904050877601829093233206093538877112548159351360434801767954017251727833433041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20655642639373595238507337271141432514046982236237904050877601829093233206093538877112548159351360434801767954017251727833433041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20655642639373595238507337271141432514046982236237904050877601829093233206093538877112548159351360434801767954017251727833433041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082E2AtanP5 * (q11EdgeS003G000082E2AtanDown ^ 2)) = q11EdgeS003G000082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082E2AtanDown ^ 2) 5 q11EdgeS003G000082E2AtanP5 q11EdgeS003G000082E2AtanP6 q11EdgeS003G000082E2AtanP5_exact hBridge19
def q11EdgeS003G000082E2AtanSeries : QI := ⟨((90801345816854582365581550768579702892054830695125708283859371449206059093365160800644529000837939715134236054215082970246690886903668950621511472753984051171 : Rat) / (715 * 2 ^ 520)), ((90801345819086632671531125818090926652773914266435741350345307111198918891765163554105044911233078275340398830497382048906637997659075806881095377968121341981 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G000082E2AtanShifted : QI := ⟨((117175021740452642544119080887517642593886179558522810310854551259340328751139607440597956449190065940059813734832352195096782895171930911275214350827579602782263620916008051 : Rat) / (68187713623046875 * 2 ^ 520)), ((23435004348133101489864842106248949293882237611285357944236869396113100759273684950951457508375530747041350752181519592958877043780439139084263737626225225193846584334760937 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS003G000082E2AtanPositive : QI := ⟨((50093163837455777652906486871101521997957231639292186683978312593323779095280923470028243912893952908471909012891029913105342687837757989192256173416996819706105541799035927 : Rat) / (13637542724609375 * 2 ^ 520)), ((250465819187491753170907801141557584583840882010980779527138808219304466183873711328394918489372023490877254148536906071405757752494657455493180373603684649734061958366178189 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G000082E2AtanValue : QI := ⟨((588321098769 : Rat) / 549755813888), ((294160549385 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_e43bf686ff24b081 : q11EdgeS003G000082E2AtanSeries.lo = N3.frac (90801345816854582365581550768579702892054830695125708283859371449206059093365160800644529000837939715134236054215082970246690886903668950621511472753984051171) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7433f3bc3d22c47d : q11EdgeS003G000082E2AtanSeries.hi = N3.frac (90801345819086632671531125818090926652773914266435741350345307111198918891765163554105044911233078275340398830497382048906637997659075806881095377968121341981) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanSeries_exact : atser q11EdgeS003G000082E2AtanRatio = q11EdgeS003G000082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082E2AtanRatio q11EdgeS003G000082E2AtanDown q11EdgeS003G000082E2AtanUp q11EdgeS003G000082E2AtanH0 q11EdgeS003G000082E2AtanP6 q11EdgeS003G000082E2AtanSeries
    q11EdgeS003G000082E2AtanDown_exact q11EdgeS003G000082E2AtanUp_exact q11EdgeS003G000082E2AtanH0_exact q11EdgeS003G000082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082E2AtanDown = N3.frac (40699264347) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082E2AtanUp = N3.frac (10174816087) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G000082E2AtanH0 = N3.frac (141958931158763294531701031188632570955843714543988172396988943972458048947297997088821325256603283790575771615725851116771) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_88e72c92203b8e81
  have hBridge7 : q11EdgeS003G000082E2AtanP6 = N3.frac (20655642639373595238507337271141432514046982236237904050877601829093233206093538877112548159351360434801767954017251727833433041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b95e3e5d3106aea8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (40699264347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40699264347 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G000082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (40699264347 : Int) * (141958931158763294531701031188632570955843714543988172396988943972458048947297997088821325256603283790575771615725851116771 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (5777624065648082349746319839918648626786117802644183188026461657571442421473946254901575555269364654300903516321925716883028094063537 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanH0) = N3.frac (5777624065648082349746319839918648626786117802644183188026461657571442421473946254901575555269364654300903516321925716883028094063537) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40699264347 : Int) * (20655642639373595238507337271141432514046982236237904050877601829093233206093538877112548159351360434801767954017251727833433041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (840669460037030743103790633297270776313458920810259659747889654183676213563719269968325145608209298390074012503501468669535388920183089227 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanP6) = N3.frac (840669460037030743103790633297270776313458920810259659747889654183676213563719269968325145608209298390074012503501468669535388920183089227) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (840669460037030743103790633297270776313458920810259659747889654183676213563719269968325145608209298390074012503501468669535388920183089227 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (840669460037030743103790633297270776313458920810259659747889654183676213563719269968325145608209298390074012503501468669535388920183089227 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanP6) / (13 : Rat)) = N3.frac (840669460037030743103790633297270776313458920810259659747889654183676213563719269968325145608209298390074012503501468669535388920183089227) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((5777624065648082349746319839918648626786117802644183188026461657571442421473946254901575555269364654300903516321925716883028094063537 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (840669460037030743103790633297270776313458920810259659747889654183676213563719269968325145608209298390074012503501468669535388920183089227 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (90801345816854582365581550768579702892054830695125708283859371449206059093365160800644529000837939715134236054215082970246690886903668950621511472753984051171 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanH0) - ((q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanP6) / (13 : Rat))) = N3.frac (90801345816854582365581550768579702892054830695125708283859371449206059093365160800644529000837939715134236054215082970246690886903668950621511472753984051171) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((5777624065648082349746319839918648626786117802644183188026461657571442421473946254901575555269364654300903516321925716883028094063537 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (840669460037030743103790633297270776313458920810259659747889654183676213563719269968325145608209298390074012503501468669535388920183089227 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (90801345816854582458055191372653084633471800357825493678339852738334621665633022760848912492847059411650002071118105793154832262288830504270404253974123866141 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanH0) + ((q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanP6) / (13 : Rat))) = N3.frac (90801345816854582458055191372653084633471800357825493678339852738334621665633022760848912492847059411650002071118105793154832262288830504270404253974123866141) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10174816087 : Int) * 1099511627776 - (40699264347 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G000082E2AtanUp - q11EdgeS003G000082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((90801345816854582458055191372653084633471800357825493678339852738334621665633022760848912492847059411650002071118105793154832262288830504270404253974123866141 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (90801345819086632671531125818090926652773914266435741350345307111198918891765163554105044911233078275340398830497382048906637997659075806881095377968121341981 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanH0) + ((q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G000082E2AtanUp - q11EdgeS003G000082E2AtanDown)) = N3.frac (90801345819086632671531125818090926652773914266435741350345307111198918891765163554105044911233078275340398830497382048906637997659075806881095377968121341981) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G000082E2AtanSeries.lo = N3.frac (90801345816854582365581550768579702892054830695125708283859371449206059093365160800644529000837939715134236054215082970246690886903668950621511472753984051171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e43bf686ff24b081
  have hBridge52 : q11EdgeS003G000082E2AtanSeries.hi = N3.frac (90801345819086632671531125818090926652773914266435741350345307111198918891765163554105044911233078275340398830497382048906637997659075806881095377968121341981) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7433f3bc3d22c47d
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (90801345816854582365581550768579702892054830695125708283859371449206059093365160800644529000837939715134236054215082970246690886903668950621511472753984051171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (90801345816854582365581550768579702892054830695125708283859371449206059093365160800644529000837939715134236054215082970246690886903668950621511472753984051171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanH0) - ((q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanP6) / (13 : Rat))) = q11EdgeS003G000082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (90801345819086632671531125818090926652773914266435741350345307111198918891765163554105044911233078275340398830497382048906637997659075806881095377968121341981 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (90801345819086632671531125818090926652773914266435741350345307111198918891765163554105044911233078275340398830497382048906637997659075806881095377968121341981 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanH0) + ((q11EdgeS003G000082E2AtanDown * q11EdgeS003G000082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G000082E2AtanUp - q11EdgeS003G000082E2AtanDown)) = q11EdgeS003G000082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e85f4c041cb97bad : q11EdgeS003G000082E2AtanShifted.lo = N3.frac (117175021740452642544119080887517642593886179558522810310854551259340328751139607440597956449190065940059813734832352195096782895171930911275214350827579602782263620916008051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03a7b071e41711fa : q11EdgeS003G000082E2AtanShifted.hi = N3.frac (23435004348133101489864842106248949293882237611285357944236869396113100759273684950951457508375530747041350752181519592958877043780439139084263737626225225193846584334760937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanShifted_exact : atanS q11EdgeS003G000082E2AtanReduced = q11EdgeS003G000082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082E2AtanReduced q11EdgeS003G000082E2AtanRatio q11EdgeS003G000082E2AtanIndex q11EdgeS003G000082E2AtanSeries q11EdgeS003G000082E2AtanShifted
    q11EdgeS003G000082E2AtanIndex_exact q11EdgeS003G000082E2AtanRatio_exact q11EdgeS003G000082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G000082E2AtanSeries.lo = N3.frac (90801345816854582365581550768579702892054830695125708283859371449206059093365160800644529000837939715134236054215082970246690886903668950621511472753984051171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e43bf686ff24b081
  have hBridge9 : q11EdgeS003G000082E2AtanSeries.hi = N3.frac (90801345819086632671531125818090926652773914266435741350345307111198918891765163554105044911233078275340398830497382048906637997659075806881095377968121341981) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7433f3bc3d22c47d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (90801345816854582365581550768579702892054830695125708283859371449206059093365160800644529000837939715134236054215082970246690886903668950621511472753984051171 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (117175021740452642544119080887517642593886179558522810310854551259340328751139607440597956449190065940059813734832352195096782895171930911275214350827579602782263620916008051 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G000082E2AtanSeries.lo) = N3.frac (117175021740452642544119080887517642593886179558522810310854551259340328751139607440597956449190065940059813734832352195096782895171930911275214350827579602782263620916008051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (90801345819086632671531125818090926652773914266435741350345307111198918891765163554105044911233078275340398830497382048906637997659075806881095377968121341981 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (23435004348133101489864842106248949293882237611285357944236869396113100759273684950951457508375530747041350752181519592958877043780439139084263737626225225193846584334760937 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G000082E2AtanSeries.hi) = N3.frac (23435004348133101489864842106248949293882237611285357944236869396113100759273684950951457508375530747041350752181519592958877043780439139084263737626225225193846584334760937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G000082E2AtanShifted.lo = N3.frac (117175021740452642544119080887517642593886179558522810310854551259340328751139607440597956449190065940059813734832352195096782895171930911275214350827579602782263620916008051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e85f4c041cb97bad
  have hBridge21 : q11EdgeS003G000082E2AtanShifted.hi = N3.frac (23435004348133101489864842106248949293882237611285357944236869396113100759273684950951457508375530747041350752181519592958877043780439139084263737626225225193846584334760937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03a7b071e41711fa
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (117175021740452642544119080887517642593886179558522810310854551259340328751139607440597956449190065940059813734832352195096782895171930911275214350827579602782263620916008051 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (117175021740452642544119080887517642593886179558522810310854551259340328751139607440597956449190065940059813734832352195096782895171930911275214350827579602782263620916008051 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G000082E2AtanSeries.lo) = q11EdgeS003G000082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (23435004348133101489864842106248949293882237611285357944236869396113100759273684950951457508375530747041350752181519592958877043780439139084263737626225225193846584334760937 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (23435004348133101489864842106248949293882237611285357944236869396113100759273684950951457508375530747041350752181519592958877043780439139084263737626225225193846584334760937 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G000082E2AtanSeries.hi) = q11EdgeS003G000082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G000082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_141716f4cd4d8ae9 : q11EdgeS003G000082E2AtanPositive.lo = N3.frac (50093163837455777652906486871101521997957231639292186683978312593323779095280923470028243912893952908471909012891029913105342687837757989192256173416996819706105541799035927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63a5518450b8bc4f : q11EdgeS003G000082E2AtanPositive.hi = N3.frac (250465819187491753170907801141557584583840882010980779527138808219304466183873711328394918489372023490877254148536906071405757752494657455493180373603684649734061958366178189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082E2AtanPositive_exact : atanP q11EdgeS003G000082E2AtanMagnitude = q11EdgeS003G000082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082E2AtanMagnitude q11EdgeS003G000082E2AtanReduced q11EdgeS003G000082E2AtanShifted q11EdgeS003G000082E2AtanPositive
    q11EdgeS003G000082E2AtanReduced_exact q11EdgeS003G000082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082E2AtanMagnitude = N3.frac (1939640647215878002049) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (1 : Int) * 1061259268550000000000 < (1939640647215878002049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 878381378665878002048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082E2AtanShifted.lo = N3.frac (117175021740452642544119080887517642593886179558522810310854551259340328751139607440597956449190065940059813734832352195096782895171930911275214350827579602782263620916008051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e85f4c041cb97bad
  have hBridge24 : q11EdgeS003G000082E2AtanShifted.hi = N3.frac (23435004348133101489864842106248949293882237611285357944236869396113100759273684950951457508375530747041350752181519592958877043780439139084263737626225225193846584334760937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03a7b071e41711fa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) - (23435004348133101489864842106248949293882237611285357944236869396113100759273684950951457508375530747041350752181519592958877043780439139084263737626225225193846584334760937 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (50093163837455777652906486871101521997957231639292186683978312593323779095280923470028243912893952908471909012891029913105342687837757989192256173416996819706105541799035927 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082E2AtanShifted.hi) = N3.frac (50093163837455777652906486871101521997957231639292186683978312593323779095280923470028243912893952908471909012891029913105342687837757989192256173416996819706105541799035927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (117175021740452642544119080887517642593886179558522810310854551259340328751139607440597956449190065940059813734832352195096782895171930911275214350827579602782263620916008051 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (250465819187491753170907801141557584583840882010980779527138808219304466183873711328394918489372023490877254148536906071405757752494657455493180373603684649734061958366178189 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082E2AtanShifted.lo) = N3.frac (250465819187491753170907801141557584583840882010980779527138808219304466183873711328394918489372023490877254148536906071405757752494657455493180373603684649734061958366178189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082E2AtanPositive.lo = N3.frac (50093163837455777652906486871101521997957231639292186683978312593323779095280923470028243912893952908471909012891029913105342687837757989192256173416996819706105541799035927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_141716f4cd4d8ae9
  have hBridge46 : q11EdgeS003G000082E2AtanPositive.hi = N3.frac (250465819187491753170907801141557584583840882010980779527138808219304466183873711328394918489372023490877254148536906071405757752494657455493180373603684649734061958366178189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63a5518450b8bc4f
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (50093163837455777652906486871101521997957231639292186683978312593323779095280923470028243912893952908471909012891029913105342687837757989192256173416996819706105541799035927 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (50093163837455777652906486871101521997957231639292186683978312593323779095280923470028243912893952908471909012891029913105342687837757989192256173416996819706105541799035927 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082E2AtanShifted.hi) = q11EdgeS003G000082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (250465819187491753170907801141557584583840882010980779527138808219304466183873711328394918489372023490877254148536906071405757752494657455493180373603684649734061958366178189 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (250465819187491753170907801141557584583840882010980779527138808219304466183873711328394918489372023490877254148536906071405757752494657455493180373603684649734061958366178189 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082E2AtanShifted.lo) = q11EdgeS003G000082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082E2AtanValue_exact : atanI q11EdgeS003G000082E2AtanArgument = q11EdgeS003G000082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082E2AtanArgument q11EdgeS003G000082E2AtanMagnitude q11EdgeS003G000082E2AtanPositive q11EdgeS003G000082E2AtanValue
    q11EdgeS003G000082E2AtanMagnitude_exact q11EdgeS003G000082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082E2AtanArgument = N3.frac (1939640647215878002049) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (0 : Int) * 1061259268550000000000 ≤ (1939640647215878002049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1939640647215878002049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082E2AtanPositive.lo = N3.frac (50093163837455777652906486871101521997957231639292186683978312593323779095280923470028243912893952908471909012891029913105342687837757989192256173416996819706105541799035927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_141716f4cd4d8ae9
  have hBridge10 : q11EdgeS003G000082E2AtanPositive.hi = N3.frac (250465819187491753170907801141557584583840882010980779527138808219304466183873711328394918489372023490877254148536906071405757752494657455493180373603684649734061958366178189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63a5518450b8bc4f
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1176642197538 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (50093163837455777652906486871101521997957231639292186683978312593323779095280923470028243912893952908471909012891029913105342687837757989192256173416996819706105541799035927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35986038864044657297174119748338415518104324044988490443315195021451353883287193125794271976155447217818515915404503472256234228590176554029004967640379789112399563275108352 rfl
  have hInt13 : (50093163837455777652906486871101521997957231639292186683978312593323779095280923470028243912893952908471909012891029913105342687837757989192256173416996819706105541799035927 : Int) * 1099511627776 < ((1176642197538 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10823446828870171444014492916296252358593657213427336046295871542323359405299653009036490344104982229439163667619605543175572540015984566633592976887697010887600436724891647 rfl
  have hBridge14 : (rdn q11EdgeS003G000082E2AtanPositive.lo) = N3.frac (1176642197538) 1099511627776 := root129_rdn_cert (1176642197538 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1176642197540 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (250465819187491753170907801141557584583840882010980779527138808219304466183873711328394918489372023490877254148536906071405757752494657455493180373603684649734061958366178189 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 179930205560814517778780630611072931531859611169299018040720926365270644215145785767121466463643586253958327706248098974292658477130099376459601153667893355634922051457777663 rfl
  have hInt17 : (250465819187491753170907801141557584583840882010980779527138808219304466183873711328394918489372023490877254148536906071405757752494657455493180373603684649734061958366178189 : Int) * 1099511627776 ≤ (1176642197540 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 54117222903759625927162432712100407851630295122780114407334406453602922227788444907032345137658560982330070208872446102866375365900706226853388568972490644365077948542222336 rfl
  have hBridge18 : (rup q11EdgeS003G000082E2AtanPositive.hi) = N3.frac (1176642197540) 1099511627776 := root129_rup_cert (1176642197540 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082E2AtanValue.lo = N3.frac (588321098769) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G000082E2AtanValue.hi = N3.frac (294160549385) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1176642197538 : Int) * 549755813888 = (588321098769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082E2AtanPositive.lo) = q11EdgeS003G000082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1176642197540 : Int) * 274877906944 = (294160549385 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082E2AtanPositive.hi) = q11EdgeS003G000082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082E2 : EV := ⟨⟨((-261991400107 : Rat) / 549755813888), ((-261991400105 : Rat) / 549755813888)⟩, ⟨((-1813208102239 : Rat) / 2199023255552), ((-1813208102223 : Rat) / 2199023255552)⟩, ⟨((588321098769 : Rat) / 549755813888), ((294160549385 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G000082E2AtU_exact : edge q11EdgeS003G000082E2U q11EdgeS003G000082Y = q11EdgeS003G000082E2 := by
  refine q11Edge082_exact q11EdgeS003G000082E2U q11EdgeS003G000082Y q11EdgeS003G000082E2LogArgument q11EdgeS003G000082E2AtanArgument q11EdgeS003G000082E2LogValue q11EdgeS003G000082E2AtanValue q11EdgeS003G000082E2
    q11EdgeS003G000082E2LogArgument_exact q11EdgeS003G000082E2AtanArgument_exact q11EdgeS003G000082E2LogValue_exact q11EdgeS003G000082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082E2U = N3.frac (1939640647215878002049) (5042953842797936005000) := rfl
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
  have hInt18 : (0 : Int) * 5042953842797936005000 ≤ (1939640647215878002049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1939640647215878002049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082E2LogValue.lo = N3.frac (-1813208102239) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G000082E2LogValue.hi = N3.frac (-1813208102223) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1813208102239 : Int) * (2199023255552 : Int) = (-1813208102239 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.lo) = N3.frac (-1813208102239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1813208102223 : Int) * (2199023255552 : Int) = (-1813208102223 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.hi) = N3.frac (-1813208102223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082E2AtanValue.lo = N3.frac (588321098769) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G000082E2AtanValue.hi = N3.frac (294160549385) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1813208102239 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4012231357791 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4012231357791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1939640647215878002049 : Int) * (-4012231357791 : Int) * (11089572776987986062221256949760000 : Int) = (-7782287027605576220055267550113759 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.lo) - (1 : Rat))) = N3.frac (-7782287027605576220055267550113759) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (588321098769 : Int) * (4331864366010932055555178496 : Int) = (975564404612689445960859375 : Int) * 1008590768559587201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082E2AtanValue.lo) = N3.frac (975564404612689445960859375) (4331864366010932055555178496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7782287027605576220055267550113759 : Int) * 4331864366010932055555178496 + (975564404612689445960859375 : Int) * 11089572776987986062221256949760000) * (11089572776987986062221256949760000 : Int) = (-5284842151797091238395467550113759 : Int) * 11089572776987986062221256949760000 * 4331864366010932055555178496 := rfl
  have hBridge57 : ((q11EdgeS003G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082E2AtanValue.lo)) = N3.frac (-5284842151797091238395467550113759) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1813208102223 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4012231357775 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4012231357775) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (443582911079519442488850277990400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1939640647215878002049 : Int) * (-4012231357775 : Int) * (443582911079519442488850277990400 : Int) = (-311291481102981678787992540083239 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.hi) - (1 : Rat))) = N3.frac (-311291481102981678787992540083239) (443582911079519442488850277990400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2165932183005466027777589248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (294160549385 : Int) * (2165932183005466027777589248 : Int) = (487782202307173831783984375 : Int) * 1008590768559587201 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082E2AtanValue.hi) = N3.frac (487782202307173831783984375) (2165932183005466027777589248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (443582911079519442488850277990400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2165932183005466027777589248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (443582911079519442488850277990400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-311291481102981678787992540083239 : Int) * 2165932183005466027777589248 + (487782202307173831783984375 : Int) * 443582911079519442488850277990400) * (443582911079519442488850277990400 : Int) = (-211393686070472478038632540083239 : Int) * 443582911079519442488850277990400 * 2165932183005466027777589248 := rfl
  have hBridge77 : ((q11EdgeS003G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082E2AtanValue.hi)) = N3.frac (-211393686070472478038632540083239) (443582911079519442488850277990400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11089572776987986062221256949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-523982800214 : Int) * 11089572776987986062221256949760000 ≤ (-5284842151797091238395467550113759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1470806328909256923887103184470016 rfl
  have hInt80 : (-5284842151797091238395467550113759 : Int) * 1099511627776 < ((-523982800214 : Int)+1) * 11089572776987986062221256949760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9618766448078729138334153765289983 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082E2AtanValue.lo))) = N3.frac (-523982800214) 1099511627776 := root129_rdn_cert (-523982800214 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (443582911079519442488850277990400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-523982800210 : Int)-1) * 443582911079519442488850277990400 < (-211393686070472478038632540083239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279682989860063847291894351527935 rfl
  have hInt84 : (-211393686070472478038632540083239 : Int) * 1099511627776 ≤ (-523982800210 : Int) * 443582911079519442488850277990400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163899921219455595196955926462464 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082E2AtanValue.hi))) = N3.frac (-523982800210) 1099511627776 := root129_rup_cert (-523982800210 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082E2.g.lo = N3.frac (-261991400107) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-523982800214 : Int) * 549755813888 = (-261991400107 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082E2AtanValue.lo))) = q11EdgeS003G000082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082E2.g.hi = N3.frac (-261991400105) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-523982800210 : Int) * 549755813888 = (-261991400105 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082E2AtanValue.hi))) = q11EdgeS003G000082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082E2.l.lo = N3.frac (-1813208102239) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1813208102239 : Int) * 2199023255552 = (-1813208102239 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.lo) = q11EdgeS003G000082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082E2.l.hi = N3.frac (-1813208102223) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1813208102223 : Int) * 2199023255552 = (-1813208102223 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082E2LogValue.hi) = q11EdgeS003G000082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082E2.a.lo = N3.frac (588321098769) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (588321098769 : Int) * 549755813888 = (588321098769 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G000082E2AtanValue.lo = q11EdgeS003G000082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082E2.a.hi = N3.frac (294160549385) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (294160549385 : Int) * 274877906944 = (294160549385 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G000082E2AtanValue.hi = q11EdgeS003G000082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082E2_exact : edge (q11EdgeS003G000082X - 2) q11EdgeS003G000082Y = q11EdgeS003G000082E2 := by
  rw [q11EdgeS003G000082E2U_exact]
  exact q11EdgeS003G000082E2AtU_exact

end Li2Lean.P0.Q11Data
end
