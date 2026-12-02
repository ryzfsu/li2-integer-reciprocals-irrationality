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
def q11EdgeS003G000082P04U : Rat := ((8243332950713298008299 : Rat) / 5042953842797936005000)
def q11EdgeS003G000082P04LogArgument : Rat := ((69078809371398889469572334352743320272873401 : Rat) / 25431383460590469848806464288075360025000000)
def q11EdgeS003G000082P04AtanArgument : Rat := ((8243332950713298008299 : Rat) / 1061259268550000000000)
theorem q11EdgeS003G000082P04U_exact : q11EdgeS003G000082X - pinnedEdge 4 = q11EdgeS003G000082P04U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 32 - (24 : Int) * 5042953842797936005000) * (5042953842797936005000 : Int) = (8243332950713298008299 : Int) * 5042953842797936005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G000082X - pinnedEdge 4) = N3.frac (8243332950713298008299) (5042953842797936005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082P04U = N3.frac (8243332950713298008299) (5042953842797936005000) := rfl
  have hInt9 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8243332950713298008299 : Int) * 5042953842797936005000 = (8243332950713298008299 : Int) * 5042953842797936005000 := rfl
  have hBridge12 : (q11EdgeS003G000082X - pinnedEdge 4) = q11EdgeS003G000082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082P04LogArgument_exact : q11EdgeS003G000082P04U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082P04LogArgument := by
  have hBridge1 : q11EdgeS003G000082P04U = N3.frac (8243332950713298008299) (5042953842797936005000) := rfl
  have hInt2 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8243332950713298008299 : Int) * (8243332950713298008299 : Int) * (25431383460590469848806464288075360025000000 : Int) = (67952538136315608450469834352743320272873401 : Int) * 5042953842797936005000 * 5042953842797936005000 := rfl
  have hBridge6 : (q11EdgeS003G000082P04U * q11EdgeS003G000082P04U) = N3.frac (67952538136315608450469834352743320272873401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04U ^ 2) = (q11EdgeS003G000082P04U * q11EdgeS003G000082P04U) := pow_two q11EdgeS003G000082P04U
  have hBridge8 : (q11EdgeS003G000082P04U ^ 2) = N3.frac (67952538136315608450469834352743320272873401) (25431383460590469848806464288075360025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((67952538136315608450469834352743320272873401 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 25431383460590469848806464288075360025000000) * (25431383460590469848806464288075360025000000 : Int) = (69078809371398889469572334352743320272873401 : Int) * 25431383460590469848806464288075360025000000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082P04U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (69078809371398889469572334352743320272873401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082P04LogArgument = N3.frac (69078809371398889469572334352743320272873401) (25431383460590469848806464288075360025000000) := rfl
  have hInt23 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69078809371398889469572334352743320272873401 : Int) * 25431383460590469848806464288075360025000000 = (69078809371398889469572334352743320272873401 : Int) * 25431383460590469848806464288075360025000000 := rfl
  have hBridge26 : ((q11EdgeS003G000082P04U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082P04AtanArgument_exact : q11EdgeS003G000082P04U / q11EdgeS003G000082Y = q11EdgeS003G000082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G000082P04U = N3.frac (8243332950713298008299) (5042953842797936005000) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8243332950713298008299 : Int) * 1008590768559587201 * (1061259268550000000000 : Int) = (8243332950713298008299 : Int) * 5042953842797936005000 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082P04U / q11EdgeS003G000082Y) = N3.frac (8243332950713298008299) (1061259268550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082P04AtanArgument = N3.frac (8243332950713298008299) (1061259268550000000000) := rfl
  have hInt10 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8243332950713298008299 : Int) * 1061259268550000000000 = (8243332950713298008299 : Int) * 1061259268550000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082P04U / q11EdgeS003G000082Y) = q11EdgeS003G000082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082P04LogK : Int := 2
def q11EdgeS003G000082P04LogDown : Rat := ((93330739181 : Rat) / 137438953472)
def q11EdgeS003G000082P04LogUp : Rat := ((746645913449 : Rat) / 1099511627776)
def q11EdgeS003G000082P04LogY : Rat := ((-44108214291 : Rat) / 230769692653)
theorem q11EdgeS003G000082P04LogK_exact : logRed q11EdgeS003G000082P04LogArgument = q11EdgeS003G000082P04LogK := by
  have hBridge1 : q11EdgeS003G000082P04LogArgument = N3.frac (69078809371398889469572334352743320272873401) (25431383460590469848806464288075360025000000) := rfl
  have hInt2 : (25431383460590469848806464288075360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7718881131026434161442631610143226849313399 : Int) * 69078809371398889469572334352743320272873401 + (20966657949888925156043282586037641316914468 : Int) * 25431383460590469848806464288075360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082P04LogArgument.num = (69078809371398889469572334352743320272873401 : Int) ∧ q11EdgeS003G000082P04LogArgument.den = (25431383460590469848806464288075360025000000 : Nat) := N3.canonical hInt2 (-7718881131026434161442631610143226849313399) (20966657949888925156043282586037641316914468) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69078809371398889469572334352743320272873401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69078809371398889469572334352743320272873401 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69078809371398889469572334352743320272873401 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25431383460590469848806464288075360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25431383460590469848806464288075360025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25431383460590469848806464288075360025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50862766921180939697612928576150720050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69078809371398889469572334352743320272873401 : Int) * 1 * (50862766921180939697612928576150720050000000 : Int) = (69078809371398889469572334352743320272873401 : Int) * 25431383460590469848806464288075360025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082P04LogArgument / pow2z (1 : Int)) = N3.frac (69078809371398889469572334352743320272873401) (50862766921180939697612928576150720050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50862766921180939697612928576150720050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50862766921180939697612928576150720049999999 rfl
  have hInt41 : (4 : Int) * 50862766921180939697612928576150720050000000 < (69078809371398889469572334352743320272873401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3785360429472909618265288753627080618620202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G000082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G000082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69078809371398889469572334352743320272873401 : Int) - (Nat.log2 25431383460590469848806464288075360025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G000082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G000082P04LogDown_exact : rdn (q11EdgeS003G000082P04LogArgument / pow2z q11EdgeS003G000082P04LogK) = q11EdgeS003G000082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G000082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P04LogArgument = N3.frac (69078809371398889469572334352743320272873401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101725533842361879395225857152301440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69078809371398889469572334352743320272873401 : Int) * 1 * (101725533842361879395225857152301440100000000 : Int) = (69078809371398889469572334352743320272873401 : Int) * 25431383460590469848806464288075360025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P04LogArgument / pow2z q11EdgeS003G000082P04LogK) = N3.frac (69078809371398889469572334352743320272873401) (101725533842361879395225857152301440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101725533842361879395225857152301440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (746645913448 : Int) * 101725533842361879395225857152301440100000000 ≤ (69078809371398889469572334352743320272873401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59073620065762643012058645427577165483186176 rfl
  have hInt18 : (69078809371398889469572334352743320272873401 : Int) * 1099511627776 < ((746645913448 : Int)+1) * 101725533842361879395225857152301440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42651913776599236383167211724724274616813823 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082P04LogArgument / pow2z q11EdgeS003G000082P04LogK)) = N3.frac (746645913448) 1099511627776 := root129_rdn_cert (746645913448 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P04LogDown = N3.frac (93330739181) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746645913448 : Int) * 137438953472 = (93330739181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082P04LogArgument / pow2z q11EdgeS003G000082P04LogK)) = q11EdgeS003G000082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P04LogUp_exact : rup (q11EdgeS003G000082P04LogArgument / pow2z q11EdgeS003G000082P04LogK) = q11EdgeS003G000082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G000082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P04LogArgument = N3.frac (69078809371398889469572334352743320272873401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101725533842361879395225857152301440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69078809371398889469572334352743320272873401 : Int) * 1 * (101725533842361879395225857152301440100000000 : Int) = (69078809371398889469572334352743320272873401 : Int) * 25431383460590469848806464288075360025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P04LogArgument / pow2z q11EdgeS003G000082P04LogK) = N3.frac (69078809371398889469572334352743320272873401) (101725533842361879395225857152301440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101725533842361879395225857152301440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((746645913449 : Int)-1) * 101725533842361879395225857152301440100000000 < (69078809371398889469572334352743320272873401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59073620065762643012058645427577165483186175 rfl
  have hInt18 : (69078809371398889469572334352743320272873401 : Int) * 1099511627776 ≤ (746645913449 : Int) * 101725533842361879395225857152301440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42651913776599236383167211724724274616813824 rfl
  have hBridge19 : (rup (q11EdgeS003G000082P04LogArgument / pow2z q11EdgeS003G000082P04LogK)) = N3.frac (746645913449) 1099511627776 := root129_rup_cert (746645913449 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P04LogUp = N3.frac (746645913449) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746645913449 : Int) * 1099511627776 = (746645913449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082P04LogArgument / pow2z q11EdgeS003G000082P04LogK)) = q11EdgeS003G000082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P04LogY_exact : logCoordinate q11EdgeS003G000082P04LogDown = q11EdgeS003G000082P04LogY := by
  have hBridge1 : q11EdgeS003G000082P04LogDown = N3.frac (93330739181) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((93330739181 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-44108214291 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082P04LogDown - (1 : Rat)) = N3.frac (-44108214291) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((93330739181 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (230769692653 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082P04LogDown + (1 : Rat)) = N3.frac (230769692653) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-44108214291 : Int) * 137438953472 * (230769692653 : Int) = (-44108214291 : Int) * 137438953472 * (230769692653 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082P04LogDown - (1 : Rat)) / (q11EdgeS003G000082P04LogDown + (1 : Rat))) = N3.frac (-44108214291) (230769692653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082P04LogDown = ((q11EdgeS003G000082P04LogDown - (1 : Rat)) / (q11EdgeS003G000082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082P04LogDown = N3.frac (-44108214291) (230769692653) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt23 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-44108214291 : Int) * 230769692653 = (-44108214291 : Int) * 230769692653 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082P04LogDown = q11EdgeS003G000082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082P04LogH0 : Rat := ((166963961200258861158664771229979866876694987689654244893687131318769935052965514538606813797368731791884415848426348 : Rat) / 164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865)
def q11EdgeS003G000082P04LogH1 : Rat := ((3166341522306187944380002470185616834634738406200965045344367637221296177744496975741689953729 : Rat) / 9289923921895762636190392088009525881357069650167391311522691763391636798728230912274460009955)
def q11EdgeS003G000082P04LogH2 : Rat := ((11941913233196639167418929821122550388634802443477419420087043243155808 : Rat) / 58147809560451951286497151714841932129858480782833451154738124331692665)
def q11EdgeS003G000082P04LogH3 : Rat := ((32109562713846068476000714180788079096550086055 : Rat) / 218376455077918709672797266692606343159744388637)
def q11EdgeS003G000082P04LogH4 : Rat := ((603310972630227893656628 : Rat) / 5272210453668848135662491)
def q11EdgeS003G000082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P04LogP1 : Rat := ((1945534567940776632681 : Rat) / 53254651047160082178409)
def q11EdgeS003G000082P04LogP2 : Rat := ((3785104755052504407298555440852601197247761 : Rat) / 2836057858154788437309055411592290170905771281)
def q11EdgeS003G000082P04LogP3 : Rat := ((7364052144231653330122323116998906288592005906861024678446677241 : Rat) / 151033271585589483861031562895693330207424625409957015986332790471929)
def q11EdgeS003G000082P04LogP4 : Rat := ((14327018006721079388451194520390376693488700300207768498670046950287995459401219513121 : Rat) / 8043224174801526091939733409532057040135991039105966503482850011594490734829637153484380961)
def q11EdgeS003G000082P04LogP5 : Rat := ((27873708787585822034506129224909253732138407637254933222848928122154219368172231456204712491705884676907401 : Rat) / 428339096723137379356650301780852606173082484829410991189794074142171427666454792586811583727890337755993724871049)
def q11EdgeS003G000082P04LogP6 : Rat := ((54229263982962811140757729929349879415114603120534072662735333284296761854010427040536278075928513978389774631403427353627372081 : Rat) / 22811049125846431764381656365386936215138331951259485663428809572451815389387649546925777000417638401245210833087281824012194726536981041)
theorem q11EdgeS003G000082P04LogH6_exact : hsum (q11EdgeS003G000082P04LogY ^ 2) 6 0 = q11EdgeS003G000082P04LogH6 := by
  have hBridge1 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt2 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge6 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge8 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082P04LogH5_exact : hsum (q11EdgeS003G000082P04LogY ^ 2) 5 1 = q11EdgeS003G000082P04LogH5 := by
  have hBridge1 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt2 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge6 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge8 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1945534567940776632681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 53254651047160082178409 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH6)) = q11EdgeS003G000082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P04LogY ^ 2) 5 0 q11EdgeS003G000082P04LogH6 q11EdgeS003G000082P04LogH5 q11EdgeS003G000082P04LogH6_exact hBridge32
theorem q11EdgeS003G000082P04LogH4_exact : hsum (q11EdgeS003G000082P04LogY ^ 2) 4 2 = q11EdgeS003G000082P04LogH4 := by
  have hBridge1 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt2 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge6 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge8 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P04LogH4 = N3.frac (603310972630227893656628) (5272210453668848135662491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (585801161518760903962499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1945534567940776632681 : Int) * (1 : Int) * (585801161518760903962499 : Int) = (1945534567940776632681 : Int) * 53254651047160082178409 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH5) = N3.frac (1945534567940776632681) (585801161518760903962499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (585801161518760903962499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5272210453668848135662491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 585801161518760903962499 + (1945534567940776632681 : Int) * 9) * (5272210453668848135662491 : Int) = (603310972630227893656628 : Int) * 9 * 585801161518760903962499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH5)) = N3.frac (603310972630227893656628) (5272210453668848135662491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5272210453668848135662491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5272210453668848135662491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (603310972630227893656628 : Int) * 5272210453668848135662491 = (603310972630227893656628 : Int) * 5272210453668848135662491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH5)) = q11EdgeS003G000082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P04LogY ^ 2) 4 1 q11EdgeS003G000082P04LogH5 q11EdgeS003G000082P04LogH4 q11EdgeS003G000082P04LogH5_exact hBridge32
theorem q11EdgeS003G000082P04LogH3_exact : hsum (q11EdgeS003G000082P04LogY ^ 2) 3 3 = q11EdgeS003G000082P04LogH3 := by
  have hBridge1 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt2 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge6 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge8 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P04LogH3 = N3.frac (32109562713846068476000714180788079096550086055) (218376455077918709672797266692606343159744388637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P04LogH4 = N3.frac (603310972630227893656628) (5272210453668848135662491) := rfl
  have hInt19 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5272210453668848135662491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31196636439702672810399609527515191879963484091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1945534567940776632681 : Int) * (603310972630227893656628 : Int) * (31196636439702672810399609527515191879963484091 : Int) = (130418039163342237943014950467555316655228852 : Int) * 53254651047160082178409 * 5272210453668848135662491 := rfl
  have hBridge23 : ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH4) = N3.frac (130418039163342237943014950467555316655228852) (31196636439702672810399609527515191879963484091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31196636439702672810399609527515191879963484091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (218376455077918709672797266692606343159744388637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31196636439702672810399609527515191879963484091 + (130418039163342237943014950467555316655228852 : Int) * 7) * (218376455077918709672797266692606343159744388637 : Int) = (32109562713846068476000714180788079096550086055 : Int) * 7 * 31196636439702672810399609527515191879963484091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH4)) = N3.frac (32109562713846068476000714180788079096550086055) (218376455077918709672797266692606343159744388637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (218376455077918709672797266692606343159744388637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (218376455077918709672797266692606343159744388637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32109562713846068476000714180788079096550086055 : Int) * 218376455077918709672797266692606343159744388637 = (32109562713846068476000714180788079096550086055 : Int) * 218376455077918709672797266692606343159744388637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH4)) = q11EdgeS003G000082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P04LogY ^ 2) 3 2 q11EdgeS003G000082P04LogH4 q11EdgeS003G000082P04LogH3 q11EdgeS003G000082P04LogH4_exact hBridge32
theorem q11EdgeS003G000082P04LogH2_exact : hsum (q11EdgeS003G000082P04LogY ^ 2) 2 4 = q11EdgeS003G000082P04LogH2 := by
  have hBridge1 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt2 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge6 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge8 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P04LogH2 = N3.frac (11941913233196639167418929821122550388634802443477419420087043243155808) (58147809560451951286497151714841932129858480782833451154738124331692665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P04LogH3 = N3.frac (32109562713846068476000714180788079096550086055) (218376455077918709672797266692606343159744388637) := rfl
  have hInt19 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (218376455077918709672797266692606343159744388637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11629561912090390257299430342968386425971696156566690230947624866338533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1945534567940776632681 : Int) * (32109562713846068476000714180788079096550086055 : Int) * (11629561912090390257299430342968386425971696156566690230947624866338533 : Int) = (62470264221249782023899895630832792532621257382145837827883675363455 : Int) * 53254651047160082178409 * 218376455077918709672797266692606343159744388637 := rfl
  have hBridge23 : ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH3) = N3.frac (62470264221249782023899895630832792532621257382145837827883675363455) (11629561912090390257299430342968386425971696156566690230947624866338533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11629561912090390257299430342968386425971696156566690230947624866338533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58147809560451951286497151714841932129858480782833451154738124331692665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11629561912090390257299430342968386425971696156566690230947624866338533 + (62470264221249782023899895630832792532621257382145837827883675363455 : Int) * 5) * (58147809560451951286497151714841932129858480782833451154738124331692665 : Int) = (11941913233196639167418929821122550388634802443477419420087043243155808 : Int) * 5 * 11629561912090390257299430342968386425971696156566690230947624866338533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH3)) = N3.frac (11941913233196639167418929821122550388634802443477419420087043243155808) (58147809560451951286497151714841932129858480782833451154738124331692665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58147809560451951286497151714841932129858480782833451154738124331692665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58147809560451951286497151714841932129858480782833451154738124331692665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11941913233196639167418929821122550388634802443477419420087043243155808 : Int) * 58147809560451951286497151714841932129858480782833451154738124331692665 = (11941913233196639167418929821122550388634802443477419420087043243155808 : Int) * 58147809560451951286497151714841932129858480782833451154738124331692665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH3)) = q11EdgeS003G000082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P04LogY ^ 2) 2 3 q11EdgeS003G000082P04LogH3 q11EdgeS003G000082P04LogH2 q11EdgeS003G000082P04LogH3_exact hBridge32
theorem q11EdgeS003G000082P04LogH1_exact : hsum (q11EdgeS003G000082P04LogY ^ 2) 1 5 = q11EdgeS003G000082P04LogH1 := by
  have hBridge1 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt2 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge6 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge8 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P04LogH1 = N3.frac (3166341522306187944380002470185616834634738406200965045344367637221296177744496975741689953729) (9289923921895762636190392088009525881357069650167391311522691763391636798728230912274460009955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P04LogH2 = N3.frac (11941913233196639167418929821122550388634802443477419420087043243155808) (58147809560451951286497151714841932129858480782833451154738124331692665) := rfl
  have hInt19 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58147809560451951286497151714841932129858480782833451154738124331692665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3096641307298587545396797362669841960452356550055797103840897254463878932909410304091486669985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1945534567940776632681 : Int) * (11941913233196639167418929821122550388634802443477419420087043243155808 : Int) * (3096641307298587545396797362669841960452356550055797103840897254463878932909410304091486669985 : Int) = (23233405002533466327735035838591624727460618715055980501156794252472414945028890550067761248 : Int) * 53254651047160082178409 * 58147809560451951286497151714841932129858480782833451154738124331692665 := rfl
  have hBridge23 : ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH2) = N3.frac (23233405002533466327735035838591624727460618715055980501156794252472414945028890550067761248) (3096641307298587545396797362669841960452356550055797103840897254463878932909410304091486669985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3096641307298587545396797362669841960452356550055797103840897254463878932909410304091486669985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9289923921895762636190392088009525881357069650167391311522691763391636798728230912274460009955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3096641307298587545396797362669841960452356550055797103840897254463878932909410304091486669985 + (23233405002533466327735035838591624727460618715055980501156794252472414945028890550067761248 : Int) * 3) * (9289923921895762636190392088009525881357069650167391311522691763391636798728230912274460009955 : Int) = (3166341522306187944380002470185616834634738406200965045344367637221296177744496975741689953729 : Int) * 3 * 3096641307298587545396797362669841960452356550055797103840897254463878932909410304091486669985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH2)) = N3.frac (3166341522306187944380002470185616834634738406200965045344367637221296177744496975741689953729) (9289923921895762636190392088009525881357069650167391311522691763391636798728230912274460009955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9289923921895762636190392088009525881357069650167391311522691763391636798728230912274460009955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9289923921895762636190392088009525881357069650167391311522691763391636798728230912274460009955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3166341522306187944380002470185616834634738406200965045344367637221296177744496975741689953729 : Int) * 9289923921895762636190392088009525881357069650167391311522691763391636798728230912274460009955 = (3166341522306187944380002470185616834634738406200965045344367637221296177744496975741689953729 : Int) * 9289923921895762636190392088009525881357069650167391311522691763391636798728230912274460009955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH2)) = q11EdgeS003G000082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P04LogY ^ 2) 1 4 q11EdgeS003G000082P04LogH2 q11EdgeS003G000082P04LogH1 q11EdgeS003G000082P04LogH2_exact hBridge32
theorem q11EdgeS003G000082P04LogH0_exact : hsum (q11EdgeS003G000082P04LogY ^ 2) 0 6 = q11EdgeS003G000082P04LogH0 := by
  have hBridge1 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt2 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge6 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge8 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P04LogH0 = N3.frac (166963961200258861158664771229979866876694987689654244893687131318769935052965514538606813797368731791884415848426348) (164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P04LogH1 = N3.frac (3166341522306187944380002470185616834634738406200965045344367637221296177744496975741689953729) (9289923921895762636190392088009525881357069650167391311522691763391636798728230912274460009955) := rfl
  have hInt19 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9289923921895762636190392088009525881357069650167391311522691763391636798728230912274460009955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1945534567940776632681 : Int) * (3166341522306187944380002470185616834634738406200965045344367637221296177744496975741689953729 : Int) * (164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865 : Int) = (2053408961850970106354405044351613500058231030331013285616412774033935401380419392684354062130951755826831773072483 : Int) * 53254651047160082178409 * 9289923921895762636190392088009525881357069650167391311522691763391636798728230912274460009955 := rfl
  have hBridge23 : ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH1) = N3.frac (2053408961850970106354405044351613500058231030331013285616412774033935401380419392684354062130951755826831773072483) (164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865 + (2053408961850970106354405044351613500058231030331013285616412774033935401380419392684354062130951755826831773072483 : Int) * 1) * (164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865 : Int) = (166963961200258861158664771229979866876694987689654244893687131318769935052965514538606813797368731791884415848426348 : Int) * 1 * 164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH1)) = N3.frac (166963961200258861158664771229979866876694987689654244893687131318769935052965514538606813797368731791884415848426348) (164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166963961200258861158664771229979866876694987689654244893687131318769935052965514538606813797368731791884415848426348 : Int) * 164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865 = (166963961200258861158664771229979866876694987689654244893687131318769935052965514538606813797368731791884415848426348 : Int) * 164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P04LogY ^ 2) * q11EdgeS003G000082P04LogH1)) = q11EdgeS003G000082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P04LogY ^ 2) 0 5 q11EdgeS003G000082P04LogH1 q11EdgeS003G000082P04LogH0 q11EdgeS003G000082P04LogH1_exact hBridge32
theorem q11EdgeS003G000082P04LogP0_exact : (q11EdgeS003G000082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P04LogP0 := by
  have hBridge1 : q11EdgeS003G000082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082P04LogP1_exact : (q11EdgeS003G000082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P04LogP1 := by
  have hBridge1 : q11EdgeS003G000082P04LogP1 = N3.frac (1945534567940776632681) (53254651047160082178409) := rfl
  have hBridge2 : q11EdgeS003G000082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt4 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge8 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge10 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1945534567940776632681 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 1 * 53254651047160082178409 := rfl
  have hBridge15 : (q11EdgeS003G000082P04LogP0 * (q11EdgeS003G000082P04LogY ^ 2)) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1945534567940776632681 : Int) * 53254651047160082178409 = (1945534567940776632681 : Int) * 53254651047160082178409 := rfl
  have hBridge19 : (q11EdgeS003G000082P04LogP0 * (q11EdgeS003G000082P04LogY ^ 2)) = q11EdgeS003G000082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P04LogY ^ 2) 0 q11EdgeS003G000082P04LogP0 q11EdgeS003G000082P04LogP1 q11EdgeS003G000082P04LogP0_exact hBridge19
theorem q11EdgeS003G000082P04LogP2_exact : (q11EdgeS003G000082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P04LogP2 := by
  have hBridge1 : q11EdgeS003G000082P04LogP2 = N3.frac (3785104755052504407298555440852601197247761) (2836057858154788437309055411592290170905771281) := rfl
  have hBridge2 : q11EdgeS003G000082P04LogP1 = N3.frac (1945534567940776632681) (53254651047160082178409) := rfl
  have hBridge3 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt4 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge8 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge10 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge9.trans hBridge8
  have hInt11 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2836057858154788437309055411592290170905771281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1945534567940776632681 : Int) * (1945534567940776632681 : Int) * (2836057858154788437309055411592290170905771281 : Int) = (3785104755052504407298555440852601197247761 : Int) * 53254651047160082178409 * 53254651047160082178409 := rfl
  have hBridge15 : (q11EdgeS003G000082P04LogP1 * (q11EdgeS003G000082P04LogY ^ 2)) = N3.frac (3785104755052504407298555440852601197247761) (2836057858154788437309055411592290170905771281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2836057858154788437309055411592290170905771281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2836057858154788437309055411592290170905771281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3785104755052504407298555440852601197247761 : Int) * 2836057858154788437309055411592290170905771281 = (3785104755052504407298555440852601197247761 : Int) * 2836057858154788437309055411592290170905771281 := rfl
  have hBridge19 : (q11EdgeS003G000082P04LogP1 * (q11EdgeS003G000082P04LogY ^ 2)) = q11EdgeS003G000082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P04LogY ^ 2) 1 q11EdgeS003G000082P04LogP1 q11EdgeS003G000082P04LogP2 q11EdgeS003G000082P04LogP1_exact hBridge19
theorem q11EdgeS003G000082P04LogP3_exact : (q11EdgeS003G000082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P04LogP3 := by
  have hBridge1 : q11EdgeS003G000082P04LogP3 = N3.frac (7364052144231653330122323116998906288592005906861024678446677241) (151033271585589483861031562895693330207424625409957015986332790471929) := rfl
  have hBridge2 : q11EdgeS003G000082P04LogP2 = N3.frac (3785104755052504407298555440852601197247761) (2836057858154788437309055411592290170905771281) := rfl
  have hBridge3 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt4 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge8 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge10 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge9.trans hBridge8
  have hInt11 : (2836057858154788437309055411592290170905771281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (151033271585589483861031562895693330207424625409957015986332790471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3785104755052504407298555440852601197247761 : Int) * (1945534567940776632681 : Int) * (151033271585589483861031562895693330207424625409957015986332790471929 : Int) = (7364052144231653330122323116998906288592005906861024678446677241 : Int) * 2836057858154788437309055411592290170905771281 * 53254651047160082178409 := rfl
  have hBridge15 : (q11EdgeS003G000082P04LogP2 * (q11EdgeS003G000082P04LogY ^ 2)) = N3.frac (7364052144231653330122323116998906288592005906861024678446677241) (151033271585589483861031562895693330207424625409957015986332790471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (151033271585589483861031562895693330207424625409957015986332790471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (151033271585589483861031562895693330207424625409957015986332790471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7364052144231653330122323116998906288592005906861024678446677241 : Int) * 151033271585589483861031562895693330207424625409957015986332790471929 = (7364052144231653330122323116998906288592005906861024678446677241 : Int) * 151033271585589483861031562895693330207424625409957015986332790471929 := rfl
  have hBridge19 : (q11EdgeS003G000082P04LogP2 * (q11EdgeS003G000082P04LogY ^ 2)) = q11EdgeS003G000082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P04LogY ^ 2) 2 q11EdgeS003G000082P04LogP2 q11EdgeS003G000082P04LogP3 q11EdgeS003G000082P04LogP2_exact hBridge19
theorem q11EdgeS003G000082P04LogP4_exact : (q11EdgeS003G000082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P04LogP4 := by
  have hBridge1 : q11EdgeS003G000082P04LogP4 = N3.frac (14327018006721079388451194520390376693488700300207768498670046950287995459401219513121) (8043224174801526091939733409532057040135991039105966503482850011594490734829637153484380961) := rfl
  have hBridge2 : q11EdgeS003G000082P04LogP3 = N3.frac (7364052144231653330122323116998906288592005906861024678446677241) (151033271585589483861031562895693330207424625409957015986332790471929) := rfl
  have hBridge3 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt4 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge8 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge10 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge9.trans hBridge8
  have hInt11 : (151033271585589483861031562895693330207424625409957015986332790471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8043224174801526091939733409532057040135991039105966503482850011594490734829637153484380961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7364052144231653330122323116998906288592005906861024678446677241 : Int) * (1945534567940776632681 : Int) * (8043224174801526091939733409532057040135991039105966503482850011594490734829637153484380961 : Int) = (14327018006721079388451194520390376693488700300207768498670046950287995459401219513121 : Int) * 151033271585589483861031562895693330207424625409957015986332790471929 * 53254651047160082178409 := rfl
  have hBridge15 : (q11EdgeS003G000082P04LogP3 * (q11EdgeS003G000082P04LogY ^ 2)) = N3.frac (14327018006721079388451194520390376693488700300207768498670046950287995459401219513121) (8043224174801526091939733409532057040135991039105966503482850011594490734829637153484380961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8043224174801526091939733409532057040135991039105966503482850011594490734829637153484380961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8043224174801526091939733409532057040135991039105966503482850011594490734829637153484380961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14327018006721079388451194520390376693488700300207768498670046950287995459401219513121 : Int) * 8043224174801526091939733409532057040135991039105966503482850011594490734829637153484380961 = (14327018006721079388451194520390376693488700300207768498670046950287995459401219513121 : Int) * 8043224174801526091939733409532057040135991039105966503482850011594490734829637153484380961 := rfl
  have hBridge19 : (q11EdgeS003G000082P04LogP3 * (q11EdgeS003G000082P04LogY ^ 2)) = q11EdgeS003G000082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P04LogY ^ 2) 3 q11EdgeS003G000082P04LogP3 q11EdgeS003G000082P04LogP4 q11EdgeS003G000082P04LogP3_exact hBridge19
theorem q11EdgeS003G000082P04LogP5_exact : (q11EdgeS003G000082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P04LogP5 := by
  have hBridge1 : q11EdgeS003G000082P04LogP5 = N3.frac (27873708787585822034506129224909253732138407637254933222848928122154219368172231456204712491705884676907401) (428339096723137379356650301780852606173082484829410991189794074142171427666454792586811583727890337755993724871049) := rfl
  have hBridge2 : q11EdgeS003G000082P04LogP4 = N3.frac (14327018006721079388451194520390376693488700300207768498670046950287995459401219513121) (8043224174801526091939733409532057040135991039105966503482850011594490734829637153484380961) := rfl
  have hBridge3 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt4 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge8 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge10 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge9.trans hBridge8
  have hInt11 : (8043224174801526091939733409532057040135991039105966503482850011594490734829637153484380961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (428339096723137379356650301780852606173082484829410991189794074142171427666454792586811583727890337755993724871049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14327018006721079388451194520390376693488700300207768498670046950287995459401219513121 : Int) * (1945534567940776632681 : Int) * (428339096723137379356650301780852606173082484829410991189794074142171427666454792586811583727890337755993724871049 : Int) = (27873708787585822034506129224909253732138407637254933222848928122154219368172231456204712491705884676907401 : Int) * 8043224174801526091939733409532057040135991039105966503482850011594490734829637153484380961 * 53254651047160082178409 := rfl
  have hBridge15 : (q11EdgeS003G000082P04LogP4 * (q11EdgeS003G000082P04LogY ^ 2)) = N3.frac (27873708787585822034506129224909253732138407637254933222848928122154219368172231456204712491705884676907401) (428339096723137379356650301780852606173082484829410991189794074142171427666454792586811583727890337755993724871049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (428339096723137379356650301780852606173082484829410991189794074142171427666454792586811583727890337755993724871049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (428339096723137379356650301780852606173082484829410991189794074142171427666454792586811583727890337755993724871049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27873708787585822034506129224909253732138407637254933222848928122154219368172231456204712491705884676907401 : Int) * 428339096723137379356650301780852606173082484829410991189794074142171427666454792586811583727890337755993724871049 = (27873708787585822034506129224909253732138407637254933222848928122154219368172231456204712491705884676907401 : Int) * 428339096723137379356650301780852606173082484829410991189794074142171427666454792586811583727890337755993724871049 := rfl
  have hBridge19 : (q11EdgeS003G000082P04LogP4 * (q11EdgeS003G000082P04LogY ^ 2)) = q11EdgeS003G000082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P04LogY ^ 2) 4 q11EdgeS003G000082P04LogP4 q11EdgeS003G000082P04LogP5 q11EdgeS003G000082P04LogP4_exact hBridge19
theorem q11EdgeS003G000082P04LogP6_exact : (q11EdgeS003G000082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P04LogP6 := by
  have hBridge1 : q11EdgeS003G000082P04LogP6 = N3.frac (54229263982962811140757729929349879415114603120534072662735333284296761854010427040536278075928513978389774631403427353627372081) (22811049125846431764381656365386936215138331951259485663428809572451815389387649546925777000417638401245210833087281824012194726536981041) := rfl
  have hBridge2 : q11EdgeS003G000082P04LogP5 = N3.frac (27873708787585822034506129224909253732138407637254933222848928122154219368172231456204712491705884676907401) (428339096723137379356650301780852606173082484829410991189794074142171427666454792586811583727890337755993724871049) := rfl
  have hBridge3 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hInt4 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge8 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge10 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge9.trans hBridge8
  have hInt11 : (428339096723137379356650301780852606173082484829410991189794074142171427666454792586811583727890337755993724871049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22811049125846431764381656365386936215138331951259485663428809572451815389387649546925777000417638401245210833087281824012194726536981041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27873708787585822034506129224909253732138407637254933222848928122154219368172231456204712491705884676907401 : Int) * (1945534567940776632681 : Int) * (22811049125846431764381656365386936215138331951259485663428809572451815389387649546925777000417638401245210833087281824012194726536981041 : Int) = (54229263982962811140757729929349879415114603120534072662735333284296761854010427040536278075928513978389774631403427353627372081 : Int) * 428339096723137379356650301780852606173082484829410991189794074142171427666454792586811583727890337755993724871049 * 53254651047160082178409 := rfl
  have hBridge15 : (q11EdgeS003G000082P04LogP5 * (q11EdgeS003G000082P04LogY ^ 2)) = N3.frac (54229263982962811140757729929349879415114603120534072662735333284296761854010427040536278075928513978389774631403427353627372081) (22811049125846431764381656365386936215138331951259485663428809572451815389387649546925777000417638401245210833087281824012194726536981041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22811049125846431764381656365386936215138331951259485663428809572451815389387649546925777000417638401245210833087281824012194726536981041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22811049125846431764381656365386936215138331951259485663428809572451815389387649546925777000417638401245210833087281824012194726536981041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54229263982962811140757729929349879415114603120534072662735333284296761854010427040536278075928513978389774631403427353627372081 : Int) * 22811049125846431764381656365386936215138331951259485663428809572451815389387649546925777000417638401245210833087281824012194726536981041 = (54229263982962811140757729929349879415114603120534072662735333284296761854010427040536278075928513978389774631403427353627372081 : Int) * 22811049125846431764381656365386936215138331951259485663428809572451815389387649546925777000417638401245210833087281824012194726536981041 := rfl
  have hBridge19 : (q11EdgeS003G000082P04LogP5 * (q11EdgeS003G000082P04LogY ^ 2)) = q11EdgeS003G000082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P04LogY ^ 2) 5 q11EdgeS003G000082P04LogP5 q11EdgeS003G000082P04LogP6 q11EdgeS003G000082P04LogP5_exact hBridge19
def q11EdgeS003G000082P04LogPositive : QI := ⟨((1098702426913 : Rat) / 1099511627776), ((549351214495 : Rat) / 549755813888)⟩
theorem q11EdgeS003G000082P04LogPositive_exact : logPos q11EdgeS003G000082P04LogArgument q11EdgeS003G000082P04LogK = q11EdgeS003G000082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082P04LogArgument q11EdgeS003G000082P04LogK q11EdgeS003G000082P04LogDown q11EdgeS003G000082P04LogUp q11EdgeS003G000082P04LogY q11EdgeS003G000082P04LogH0 q11EdgeS003G000082P04LogP6 q11EdgeS003G000082P04LogPositive
    q11EdgeS003G000082P04LogDown_exact q11EdgeS003G000082P04LogUp_exact q11EdgeS003G000082P04LogY_exact q11EdgeS003G000082P04LogH0_exact q11EdgeS003G000082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P04LogDown = N3.frac (93330739181) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G000082P04LogUp = N3.frac (746645913449) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G000082P04LogY = N3.frac (-44108214291) (230769692653) := rfl
  have hBridge7 : q11EdgeS003G000082P04LogH0 = N3.frac (166963961200258861158664771229979866876694987689654244893687131318769935052965514538606813797368731791884415848426348) (164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865) := rfl
  have hBridge8 : q11EdgeS003G000082P04LogP6 = N3.frac (54229263982962811140757729929349879415114603120534072662735333284296761854010427040536278075928513978389774631403427353627372081) (22811049125846431764381656365386936215138331951259485663428809572451815389387649546925777000417638401245210833087281824012194726536981041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (93330739181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93330739180 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (230769692653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230769692652 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-44108214291 : Int) * 1 < (0 : Int) * 230769692653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44108214290 rfl
  have hBridge16 : q11EdgeS003G000082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G000082P04LogY) = N3.frac (44108214291) (230769692653) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-44108214291) (230769692653))
  have hInt18 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-44108214291 : Int) * (166963961200258861158664771229979866876694987689654244893687131318769935052965514538606813797368731791884415848426348 : Int) * (38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845 : Int) = (-7364482179495227412658002280844443611812915390860876437468544501317361725844355350301945335567075473819342228945745932714539268 : Int) * 230769692653 * 164910552238407891052310366185628253376636756659323231608070718544735999651585095145922459735237780036057584075353865 := rfl
  have hBridge22 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogH0) = N3.frac (-7364482179495227412658002280844443611812915390860876437468544501317361725844355350301945335567075473819342228945745932714539268) (38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7364482179495227412658002280844443611812915390860876437468544501317361725844355350301945335567075473819342228945745932714539268 : Int) * (38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845 : Int) = (-14728964358990454825316004561688887223625830781721752874937089002634723451688710700603890671134150947638684457891491865429078536 : Int) * 1 * 38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogH0)) = N3.frac (-14728964358990454825316004561688887223625830781721752874937089002634723451688710700603890671134150947638684457891491865429078536) (38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22811049125846431764381656365386936215138331951259485663428809572451815389387649546925777000417638401245210833087281824012194726536981041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5264098795864065376743091352031404337788787950271241282800326187180369773060883403818136259389594666495447596439738109650487412366926497870057991773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44108214291 : Int) * (54229263982962811140757729929349879415114603120534072662735333284296761854010427040536278075928513978389774631403427353627372081 : Int) * (5264098795864065376743091352031404337788787950271241282800326187180369773060883403818136259389594666495447596439738109650487412366926497870057991773 : Int) = (2391955996603731846880304115838468771556884658763934179374895050721066397094086373652395096932620063356005122565137911785647163911938609571 : Int) * 230769692653 * 22811049125846431764381656365386936215138331951259485663428809572451815389387649546925777000417638401245210833087281824012194726536981041 := rfl
  have hBridge32 : ((-q11EdgeS003G000082P04LogY) * q11EdgeS003G000082P04LogP6) = N3.frac (2391955996603731846880304115838468771556884658763934179374895050721066397094086373652395096932620063356005122565137911785647163911938609571) (5264098795864065376743091352031404337788787950271241282800326187180369773060883403818136259389594666495447596439738109650487412366926497870057991773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (230769692653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-44108214291 : Int) * (-44108214291 : Int) * (53254651047160082178409 : Int) = (1945534567940776632681 : Int) * 230769692653 * 230769692653 := rfl
  have hBridge37 : (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) = N3.frac (1945534567940776632681) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G000082P04LogY ^ 2) = (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogY) := pow_two q11EdgeS003G000082P04LogY
  have hBridge39 : (q11EdgeS003G000082P04LogY ^ 2) = N3.frac (1945534567940776632681) (53254651047160082178409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 53254651047160082178409 - (1945534567940776632681 : Int) * 1) * (53254651047160082178409 : Int) = (51309116479219305545728 : Int) * 1 * 53254651047160082178409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G000082P04LogY ^ 2)) = N3.frac (51309116479219305545728) (53254651047160082178409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5264098795864065376743091352031404337788787950271241282800326187180369773060883403818136259389594666495447596439738109650487412366926497870057991773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (53254651047160082178409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5071787214151896669347581977301543982869516519472968105994758567615620373541337841252163327617462681846356804530549129994892571564908068260666146816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (51309116479219305545728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2391955996603731846880304115838468771556884658763934179374895050721066397094086373652395096932620063356005122565137911785647163911938609571 : Int) * 53254651047160082178409 * (5071787214151896669347581977301543982869516519472968105994758567615620373541337841252163327617462681846356804530549129994892571564908068260666146816 : Int) = (2391955996603731846880304115838468771556884658763934179374895050721066397094086373652395096932620063356005122565137911785647163911938609571 : Int) * 5264098795864065376743091352031404337788787950271241282800326187180369773060883403818136259389594666495447596439738109650487412366926497870057991773 * (51309116479219305545728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G000082P04LogY) * q11EdgeS003G000082P04LogP6) / ((1 : Rat) - (q11EdgeS003G000082P04LogY ^ 2))) = N3.frac (2391955996603731846880304115838468771556884658763934179374895050721066397094086373652395096932620063356005122565137911785647163911938609571) (5071787214151896669347581977301543982869516519472968105994758567615620373541337841252163327617462681846356804530549129994892571564908068260666146816) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5071787214151896669347581977301543982869516519472968105994758567615620373541337841252163327617462681846356804530549129994892571564908068260666146816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2535893607075948334673790988650771991434758259736484052997379283807810186770668920626081663808731340923178402265274564997446285782454034130333073408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2391955996603731846880304115838468771556884658763934179374895050721066397094086373652395096932620063356005122565137911785647163911938609571 : Int) * (2535893607075948334673790988650771991434758259736484052997379283807810186770668920626081663808731340923178402265274564997446285782454034130333073408 : Int) = (2391955996603731846880304115838468771556884658763934179374895050721066397094086373652395096932620063356005122565137911785647163911938609571 : Int) * 1 * 5071787214151896669347581977301543982869516519472968105994758567615620373541337841252163327617462681846356804530549129994892571564908068260666146816 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G000082P04LogY) * q11EdgeS003G000082P04LogP6) / ((1 : Rat) - (q11EdgeS003G000082P04LogY ^ 2)))) = N3.frac (2391955996603731846880304115838468771556884658763934179374895050721066397094086373652395096932620063356005122565137911785647163911938609571) (2535893607075948334673790988650771991434758259736484052997379283807810186770668920626081663808731340923178402265274564997446285782454034130333073408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G000082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G000082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G000082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G000082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((746645913449 : Int) * 137438953472 - (93330739181 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G000082P04LogUp - q11EdgeS003G000082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (746645913448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (93330739181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (746645913448 : Int) = (1 : Int) * 1099511627776 * (93330739181 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G000082P04LogUp - q11EdgeS003G000082P04LogDown) / q11EdgeS003G000082P04LogDown) = N3.frac (1) (746645913448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2535893607075948334673790988650771991434758259736484052997379283807810186770668920626081663808731340923178402265274564997446285782454034130333073408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14728964358990454825316004561688887223625830781721752874937089002634723451688710700603890671134150947638684457891491865429078536 : Int) * 2535893607075948334673790988650771991434758259736484052997379283807810186770668920626081663808731340923178402265274564997446285782454034130333073408 - (2391955996603731846880304115838468771556884658763934179374895050721066397094086373652395096932620063356005122565137911785647163911938609571 : Int) * 38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845) * (976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080 : Int) = (-377865074877758539216478330767516741001493672622618269635446203706865491882630313802740091170760254054036031395337650644769830725983553880705190331939 : Int) * 38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845 * 2535893607075948334673790988650771991434758259736484052997379283807810186770668920626081663808731340923178402265274564997446285782454034130333073408 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P04LogY) * q11EdgeS003G000082P04LogP6) / ((1 : Rat) - (q11EdgeS003G000082P04LogY ^ 2))))) = N3.frac (-377865074877758539216478330767516741001493672622618269635446203706865491882630313802740091170760254054036031395337650644769830725983553880705190331939) (976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G000082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (93109039184974680790844872534804078741300766944746624031447508265114490690871003574470657402645260453741425025189467193986589434265594781892608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-377865074877758539216478330767516741001493672622618269635446203706865491882630313802740091170760254054036031395337650644769830725983553880705190331939 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080) * (93109039184974680790844872534804078741300766944746624031447508265114490690871003574470657402645260453741425025189467193986589434265594781892608000000000000000000000 : Int) = (93040514293637051718096681237375914402013511298863235319044611644457525833724860169087564694718385518066942999925078672303706515382778662533786825549851795742757197 : Int) * 976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P04LogY) * q11EdgeS003G000082P04LogP6) / ((1 : Rat) - (q11EdgeS003G000082P04LogY ^ 2))))) + ((q11EdgeS003G000082P04LogK : Rat) * L2.lo)) = N3.frac (93040514293637051718096681237375914402013511298863235319044611644457525833724860169087564694718385518066942999925078672303706515382778662533786825549851795742757197) (93109039184974680790844872534804078741300766944746624031447508265114490690871003574470657402645260453741425025189467193986589434265594781892608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2535893607075948334673790988650771991434758259736484052997379283807810186770668920626081663808731340923178402265274564997446285782454034130333073408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14728964358990454825316004561688887223625830781721752874937089002634723451688710700603890671134150947638684457891491865429078536 : Int) * 2535893607075948334673790988650771991434758259736484052997379283807810186770668920626081663808731340923178402265274564997446285782454034130333073408 + (2391955996603731846880304115838468771556884658763934179374895050721066397094086373652395096932620063356005122565137911785647163911938609571 : Int) * 38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845) * (976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080 : Int) = (-377865073035952421831604808669682571805872718523817082387216885588196302827409188040293583458416029415918582611213706269613638651035237668512460962269 : Int) * 38056357455293890200191571950223315977439673785094773185177214672857594070621007491100288219270590252795027934879118618265653845 * 2535893607075948334673790988650771991434758259736484052997379283807810186770668920626081663808731340923178402265274564997446285782454034130333073408 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P04LogY) * q11EdgeS003G000082P04LogP6) / ((1 : Rat) - (q11EdgeS003G000082P04LogY ^ 2))))) = N3.frac (-377865073035952421831604808669682571805872718523817082387216885588196302827409188040293583458416029415918582611213706269613638651035237668512460962269) (976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746645913448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-377865073035952421831604808669682571805872718523817082387216885588196302827409188040293583458416029415918582611213706269613638651035237668512460962269 : Int) * 746645913448 + (1 : Int) * 976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080) * (976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080 : Int) = (-377865073034644815346201824345855070250184397867658861005457760923469311715534830397105097525737255424255052514330738129039940793605192136477807737309 : Int) * 976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080 * 746645913448 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P04LogY) * q11EdgeS003G000082P04LogP6) / ((1 : Rat) - (q11EdgeS003G000082P04LogY ^ 2))))) + ((q11EdgeS003G000082P04LogUp - q11EdgeS003G000082P04LogDown) / q11EdgeS003G000082P04LogDown)) = N3.frac (-377865073034644815346201824345855070250184397867658861005457760923469311715534830397105097525737255424255052514330738129039940793605192136477807737309) (976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G000082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (93109039184974680790844872534804078741300766944746624031447508265114490690871003574470657402645260453741425025189467193986589434265594781892608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-377865073034644815346201824345855070250184397867658861005457760923469311715534830397105097525737255424255052514330738129039940793605192136477807737309 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080) * (93109039184974680790844872534804078741300766944746624031447508265114490690871003574470657402645260453741425025189467193986589434265594781892608000000000000000000000 : Int) = (93040514469410073785379276347230626980692414288843980926744311679876348397649980089261878000462214644297474860480692728723149388586306414387292554718027455521386163 : Int) * 976319038724240108849409530630547216702381929998546360403991024266006921906707534441041440566361566255423684872130707524016820026244803140178233262080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P04LogY) * q11EdgeS003G000082P04LogP6) / ((1 : Rat) - (q11EdgeS003G000082P04LogY ^ 2))))) + ((q11EdgeS003G000082P04LogUp - q11EdgeS003G000082P04LogDown) / q11EdgeS003G000082P04LogDown)) + ((q11EdgeS003G000082P04LogK : Rat) * L2.hi)) = N3.frac (93040514469410073785379276347230626980692414288843980926744311679876348397649980089261878000462214644297474860480692728723149388586306414387292554718027455521386163) (93109039184974680790844872534804078741300766944746624031447508265114490690871003574470657402645260453741425025189467193986589434265594781892608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (93109039184974680790844872534804078741300766944746624031447508265114490690871003574470657402645260453741425025189467193986589434265594781892608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1098702426913 : Int) * 93109039184974680790844872534804078741300766944746624031447508265114490690871003574470657402645260453741425025189467193986589434265594781892608000000000000000000000 ≤ (93040514293637051718096681237375914402013511298863235319044611644457525833724860169087564694718385518066942999925078672303706515382778662533786825549851795742757197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43772264551235858159210122936014531497159884829530279111341262068474840740645636576603884341802308645132133351047267563363082277606820222742190172675632635809103872 rfl
  have hInt115 : (93040514293637051718096681237375914402013511298863235319044611644457525833724860169087564694718385518066942999925078672303706515382778662533786825549851795742757197 : Int) * 1099511627776 < ((1098702426913 : Int)+1) * 93109039184974680790844872534804078741300766944746624031447508265114490690871003574470657402645260453741425025189467193986589434265594781892608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49336774633738822631634749598789547244140882115216344920106246196639649950225366997866773060842951808609291674142199630623507156658774559150417827324367364190896127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P04LogY) * q11EdgeS003G000082P04LogP6) / ((1 : Rat) - (q11EdgeS003G000082P04LogY ^ 2))))) + ((q11EdgeS003G000082P04LogK : Rat) * L2.lo))) = N3.frac (1098702426913) 1099511627776 := root129_rdn_cert (1098702426913 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (93109039184974680790844872534804078741300766944746624031447508265114490690871003574470657402645260453741425025189467193986589434265594781892608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1098702428990 : Int)-1) * 93109039184974680790844872534804078741300766944746624031447508265114490690871003574470657402645260453741425025189467193986589434265594781892608000000000000000000000 < (93040514469410073785379276347230626980692414288843980926744311679876348397649980089261878000462214644297474860480692728723149388586306414387292554718027455521386163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13888528848453278595147306930610162700490729555598294756588554861418585699304620436932249499173471707666840006681308578256586928269938383530604312178738860012863487 rfl
  have hInt119 : (93040514469410073785379276347230626980692414288843980926744311679876348397649980089261878000462214644297474860480692728723149388586306414387292554718027455521386163 : Int) * 1099511627776 ≤ (1098702428990 : Int) * 93109039184974680790844872534804078741300766944746624031447508265114490690871003574470657402645260453741425025189467193986589434265594781892608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79220510336521402195697565604193916040810037389148329274858953403695904991566383137538407903471788746074585018508158615730002505995656398362003687821261139987136512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P04LogY) * q11EdgeS003G000082P04LogP6) / ((1 : Rat) - (q11EdgeS003G000082P04LogY ^ 2))))) + ((q11EdgeS003G000082P04LogUp - q11EdgeS003G000082P04LogDown) / q11EdgeS003G000082P04LogDown)) + ((q11EdgeS003G000082P04LogK : Rat) * L2.hi))) = N3.frac (1098702428990) 1099511627776 := root129_rup_cert (1098702428990 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G000082P04LogPositive.lo = N3.frac (1098702426913) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G000082P04LogPositive.hi = N3.frac (549351214495) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1098702426913 : Int) * 1099511627776 = (1098702426913 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P04LogY) * q11EdgeS003G000082P04LogP6) / ((1 : Rat) - (q11EdgeS003G000082P04LogY ^ 2))))) + ((q11EdgeS003G000082P04LogK : Rat) * L2.lo))) = q11EdgeS003G000082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1098702428990 : Int) * 549755813888 = (549351214495 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G000082P04LogY * q11EdgeS003G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P04LogY) * q11EdgeS003G000082P04LogP6) / ((1 : Rat) - (q11EdgeS003G000082P04LogY ^ 2))))) + ((q11EdgeS003G000082P04LogUp - q11EdgeS003G000082P04LogDown) / q11EdgeS003G000082P04LogDown)) + ((q11EdgeS003G000082P04LogK : Rat) * L2.hi))) = q11EdgeS003G000082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G000082P04LogValue : QI := ⟨((1098702426913 : Rat) / 1099511627776), ((549351214495 : Rat) / 549755813888)⟩
theorem q11EdgeS003G000082P04LogValue_exact : logI q11EdgeS003G000082P04LogArgument = q11EdgeS003G000082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082P04LogArgument q11EdgeS003G000082P04LogK q11EdgeS003G000082P04LogPositive q11EdgeS003G000082P04LogValue q11EdgeS003G000082P04LogK_exact q11EdgeS003G000082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P04LogArgument = N3.frac (69078809371398889469572334352743320272873401) (25431383460590469848806464288075360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt7 : (0 : Int) * 25431383460590469848806464288075360025000000 < (69078809371398889469572334352743320272873401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69078809371398889469572334352743320272873400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P04LogPositive.lo = N3.frac (1098702426913) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G000082P04LogPositive.hi = N3.frac (549351214495) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G000082P04LogValue.lo = N3.frac (1098702426913) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G000082P04LogValue.hi = N3.frac (549351214495) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1098702426913 : Int) * 1099511627776 = (1098702426913 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G000082P04LogPositive.lo = q11EdgeS003G000082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (549351214495 : Int) * 549755813888 = (549351214495 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G000082P04LogPositive.hi = q11EdgeS003G000082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082P04AtanMagnitude : Rat := ((8243332950713298008299 : Rat) / 1061259268550000000000)
def q11EdgeS003G000082P04AtanReduced : Rat := ((1061259268550000000000 : Rat) / 8243332950713298008299)
def q11EdgeS003G000082P04AtanRatio : Rat := ((-3998295876513298008299 : Rat) / 34034591071403192033196)
def q11EdgeS003G000082P04AtanDown : Rat := ((-129167786923 : Rat) / 1099511627776)
def q11EdgeS003G000082P04AtanUp : Rat := ((-64583893461 : Rat) / 549755813888)
def q11EdgeS003G000082P04AtanIndex : Nat := 1
theorem q11EdgeS003G000082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082P04AtanArgument = q11EdgeS003G000082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082P04AtanArgument = N3.frac (8243332950713298008299) (1061259268550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (0 : Int) * 1061259268550000000000 ≤ (8243332950713298008299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8243332950713298008299 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082P04AtanMagnitude = N3.frac (8243332950713298008299) (1061259268550000000000) := rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8243332950713298008299 : Int) * 1061259268550000000000 = (8243332950713298008299 : Int) * 1061259268550000000000 := rfl
  have hBridge11 : q11EdgeS003G000082P04AtanArgument = q11EdgeS003G000082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082P04AtanMagnitude = q11EdgeS003G000082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G000082P04AtanMagnitude = N3.frac (8243332950713298008299) (1061259268550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (1 : Int) * 1061259268550000000000 < (8243332950713298008299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7182073682163298008298 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8243332950713298008299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8243332950713298008299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1061259268550000000000 * (8243332950713298008299 : Int) = (1061259268550000000000 : Int) * 1 * (8243332950713298008299 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082P04AtanMagnitude) = N3.frac (1061259268550000000000) (8243332950713298008299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082P04AtanReduced = N3.frac (1061259268550000000000) (8243332950713298008299) := rfl
  have hInt14 : (8243332950713298008299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8243332950713298008299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1061259268550000000000 : Int) * 8243332950713298008299 = (1061259268550000000000 : Int) * 8243332950713298008299 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082P04AtanMagnitude) = q11EdgeS003G000082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082P04AtanIndex_exact : atIdx q11EdgeS003G000082P04AtanReduced = q11EdgeS003G000082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G000082P04AtanReduced = N3.frac (1061259268550000000000) (8243332950713298008299) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8243332950713298008299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8243332950713298008298 rfl
  have hInt12 : (1 : Int) * 8243332950713298008299 ≤ (1061259268550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246741197686701991701 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G000082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8243332950713298008299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8243332950713298008298 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1061259268550000000000 : Int) * 8 < (3 : Int) * 8243332950713298008299 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16239924703739894024896 rfl
  have hBridge25 : q11EdgeS003G000082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G000082P04AtanIndex]
theorem q11EdgeS003G000082P04AtanRatio_exact : (q11EdgeS003G000082P04AtanReduced - (q11EdgeS003G000082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082P04AtanReduced * ((q11EdgeS003G000082P04AtanIndex : Rat) / 4)) = q11EdgeS003G000082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G000082P04AtanReduced = N3.frac (1061259268550000000000) (8243332950713298008299) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G000082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G000082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G000082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8243332950713298008299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32973331802853192033196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1061259268550000000000 : Int) * 4 - (1 : Int) * 8243332950713298008299) * (32973331802853192033196 : Int) = (-3998295876513298008299 : Int) * 8243332950713298008299 * 4 := rfl
  have hBridge16 : (q11EdgeS003G000082P04AtanReduced - ((q11EdgeS003G000082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3998295876513298008299) (32973331802853192033196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8243332950713298008299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8243332950713298008299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061259268550000000000 : Int) * (1 : Int) * (8243332950713298008299 : Int) = (265314817137500000000 : Int) * 8243332950713298008299 * 4 := rfl
  have hBridge22 : (q11EdgeS003G000082P04AtanReduced * ((q11EdgeS003G000082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (265314817137500000000) (8243332950713298008299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8243332950713298008299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8243332950713298008299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8243332950713298008299 + (265314817137500000000 : Int) * 1) * (8243332950713298008299 : Int) = (8508647767850798008299 : Int) * 1 * 8243332950713298008299 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082P04AtanReduced * ((q11EdgeS003G000082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8508647767850798008299) (8243332950713298008299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32973331802853192033196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8243332950713298008299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34034591071403192033196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8508647767850798008299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3998295876513298008299 : Int) * 8243332950713298008299 * (34034591071403192033196 : Int) = (-3998295876513298008299 : Int) * 32973331802853192033196 * (8508647767850798008299 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082P04AtanReduced - ((q11EdgeS003G000082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P04AtanReduced * ((q11EdgeS003G000082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3998295876513298008299) (34034591071403192033196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082P04AtanRatio = N3.frac (-3998295876513298008299) (34034591071403192033196) := rfl
  have hInt35 : (34034591071403192033196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34034591071403192033196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3998295876513298008299 : Int) * 34034591071403192033196 = (-3998295876513298008299 : Int) * 34034591071403192033196 := rfl
  have hBridge38 : ((q11EdgeS003G000082P04AtanReduced - ((q11EdgeS003G000082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P04AtanReduced * ((q11EdgeS003G000082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082P04AtanDown_exact : rdn q11EdgeS003G000082P04AtanRatio = q11EdgeS003G000082P04AtanDown := by
  have hBridge1 : q11EdgeS003G000082P04AtanRatio = N3.frac (-3998295876513298008299) (34034591071403192033196) := rfl
  have hInt2 : 0 < (34034591071403192033196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-129167786923 : Int) * 34034591071403192033196 ≤ (-3998295876513298008299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7240806750899823782884 rfl
  have hInt4 : (-3998295876513298008299 : Int) * 1099511627776 < ((-129167786923 : Int)+1) * 34034591071403192033196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26793784320503368250311 rfl
  have hBridge5 : (rdn q11EdgeS003G000082P04AtanRatio) = N3.frac (-129167786923) 1099511627776 := root129_rdn_cert (-129167786923 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-129167786923 : Int) * 1099511627776 = (-129167786923 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082P04AtanRatio) = q11EdgeS003G000082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082P04AtanUp_exact : rup q11EdgeS003G000082P04AtanRatio = q11EdgeS003G000082P04AtanUp := by
  have hBridge1 : q11EdgeS003G000082P04AtanRatio = N3.frac (-3998295876513298008299) (34034591071403192033196) := rfl
  have hInt2 : 0 < (34034591071403192033196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-129167786922 : Int)-1) * 34034591071403192033196 < (-3998295876513298008299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7240806750899823782883 rfl
  have hInt4 : (-3998295876513298008299 : Int) * 1099511627776 ≤ (-129167786922 : Int) * 34034591071403192033196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26793784320503368250312 rfl
  have hBridge5 : (rup q11EdgeS003G000082P04AtanRatio) = N3.frac (-129167786922) 1099511627776 := root129_rup_cert (-129167786922 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P04AtanUp = N3.frac (-64583893461) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-129167786922 : Int) * 549755813888 = (-64583893461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082P04AtanRatio) = q11EdgeS003G000082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082P04AtanH0 : Rat := ((1272381720961857771966559223157051966087886249329954602981784236705268606416967130000535615304684690222267645177115924260379 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G000082P04AtanH1 : Rat := ((349547939465413894402745540271266606398533791402425155698815175652784590798697892177800105561705229 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G000082P04AtanH2 : Rat := ((173211851021719319328878043417372985940918262443668598476230667426463378059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G000082P04AtanH3 : Rat := ((143153101341334414415970089795231614063941756352399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G000082P04AtanH4 : Rat := ((13148025161153651153496575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G000082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P04AtanP1 : Rat := ((16684317178585529807929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G000082P04AtanP2 : Rat := ((278366439715644213749664555764697371631269041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G000082P04AtanP3 : Rat := ((4644353972089416038780412853336020591704114304425954392987254026089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G000082P04AtanP4 : Rat := ((77487874759963384257044560338847030117751841566567171287431395592854703491283024125059681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G000082P04AtanP5 : Rat := ((1292832279989741179035851092935983129088289765692370400447518123258185772230958564289576850825224686291592010649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G000082P04AtanP6 : Rat := ((21570023818062736253748628170373181666817795346650661255114215565617630311104289420474198128550473241004848195951254777804939892635921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G000082P04AtanH6_exact : hsum (-q11EdgeS003G000082P04AtanDown ^ 2) 6 0 = q11EdgeS003G000082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129167786923 : Int) * (-129167786923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04AtanDown ^ 2) = (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) := pow_two q11EdgeS003G000082P04AtanDown
  have hBridge8 : (q11EdgeS003G000082P04AtanDown ^ 2) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P04AtanDown ^ 2)) = N3.frac (-16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082P04AtanH5_exact : hsum (-q11EdgeS003G000082P04AtanDown ^ 2) 5 1 = q11EdgeS003G000082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129167786923 : Int) * (-129167786923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04AtanDown ^ 2) = (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) := pow_two q11EdgeS003G000082P04AtanDown
  have hBridge8 : (q11EdgeS003G000082P04AtanDown ^ 2) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P04AtanDown ^ 2)) = N3.frac (-16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16684317178585529807929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH6)) = q11EdgeS003G000082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P04AtanDown ^ 2) 5 0 q11EdgeS003G000082P04AtanH6 q11EdgeS003G000082P04AtanH5 q11EdgeS003G000082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ec0fe474e6579de1 : q11EdgeS003G000082P04AtanH4 = N3.frac (13148025161153651153496575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanH4_exact : hsum (-q11EdgeS003G000082P04AtanDown ^ 2) 4 2 = q11EdgeS003G000082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129167786923 : Int) * (-129167786923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04AtanDown ^ 2) = (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) := pow_two q11EdgeS003G000082P04AtanDown
  have hBridge8 : (q11EdgeS003G000082P04AtanDown ^ 2) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P04AtanDown ^ 2)) = N3.frac (-16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P04AtanH4 = N3.frac (13148025161153651153496575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec0fe474e6579de1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16684317178585529807929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16684317178585529807929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH5) = N3.frac (-16684317178585529807929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16684317178585529807929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13148025161153651153496575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH5)) = N3.frac (13148025161153651153496575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13148025161153651153496575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13148025161153651153496575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH5)) = q11EdgeS003G000082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P04AtanDown ^ 2) 4 1 q11EdgeS003G000082P04AtanH5 q11EdgeS003G000082P04AtanH4 q11EdgeS003G000082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4348e5e267ddf9b1 : q11EdgeS003G000082P04AtanH3 = N3.frac (143153101341334414415970089795231614063941756352399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanH3_exact : hsum (-q11EdgeS003G000082P04AtanDown ^ 2) 3 3 = q11EdgeS003G000082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129167786923 : Int) * (-129167786923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04AtanDown ^ 2) = (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) := pow_two q11EdgeS003G000082P04AtanDown
  have hBridge8 : (q11EdgeS003G000082P04AtanDown ^ 2) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P04AtanDown ^ 2)) = N3.frac (-16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P04AtanH3 = N3.frac (143153101341334414415970089795231614063941756352399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4348e5e267ddf9b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P04AtanH4 = N3.frac (13148025161153651153496575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec0fe474e6579de1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16684317178585529807929 : Int) * (13148025161153651153496575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-219365822060710640884958377668629268856509343175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH4) = N3.frac (-219365822060710640884958377668629268856509343175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-219365822060710640884958377668629268856509343175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143153101341334414415970089795231614063941756352399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH4)) = N3.frac (143153101341334414415970089795231614063941756352399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143153101341334414415970089795231614063941756352399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143153101341334414415970089795231614063941756352399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH4)) = q11EdgeS003G000082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P04AtanDown ^ 2) 3 2 q11EdgeS003G000082P04AtanH4 q11EdgeS003G000082P04AtanH3 q11EdgeS003G000082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5f8c30c2d4abf86b : q11EdgeS003G000082P04AtanH2 = N3.frac (173211851021719319328878043417372985940918262443668598476230667426463378059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanH2_exact : hsum (-q11EdgeS003G000082P04AtanDown ^ 2) 2 4 = q11EdgeS003G000082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129167786923 : Int) * (-129167786923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04AtanDown ^ 2) = (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) := pow_two q11EdgeS003G000082P04AtanDown
  have hBridge8 : (q11EdgeS003G000082P04AtanDown ^ 2) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P04AtanDown ^ 2)) = N3.frac (-16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P04AtanH2 = N3.frac (173211851021719319328878043417372985940918262443668598476230667426463378059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5f8c30c2d4abf86b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P04AtanH3 = N3.frac (143153101341334414415970089795231614063941756352399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4348e5e267ddf9b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16684317178585529807929 : Int) * (143153101341334414415970089795231614063941756352399 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-341201678268145859973681831235189425200528669403535675561669300301195953 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH3) = N3.frac (-341201678268145859973681831235189425200528669403535675561669300301195953) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-341201678268145859973681831235189425200528669403535675561669300301195953 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173211851021719319328878043417372985940918262443668598476230667426463378059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH3)) = N3.frac (173211851021719319328878043417372985940918262443668598476230667426463378059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173211851021719319328878043417372985940918262443668598476230667426463378059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173211851021719319328878043417372985940918262443668598476230667426463378059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH3)) = q11EdgeS003G000082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P04AtanDown ^ 2) 2 3 q11EdgeS003G000082P04AtanH3 q11EdgeS003G000082P04AtanH2 q11EdgeS003G000082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e6d5ed7548f677c0 : q11EdgeS003G000082P04AtanH1 = N3.frac (349547939465413894402745540271266606398533791402425155698815175652784590798697892177800105561705229) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanH1_exact : hsum (-q11EdgeS003G000082P04AtanDown ^ 2) 1 5 = q11EdgeS003G000082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129167786923 : Int) * (-129167786923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04AtanDown ^ 2) = (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) := pow_two q11EdgeS003G000082P04AtanDown
  have hBridge8 : (q11EdgeS003G000082P04AtanDown ^ 2) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P04AtanDown ^ 2)) = N3.frac (-16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P04AtanH1 = N3.frac (349547939465413894402745540271266606398533791402425155698815175652784590798697892177800105561705229) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e6d5ed7548f677c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P04AtanH2 = N3.frac (173211851021719319328878043417372985940918262443668598476230667426463378059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5f8c30c2d4abf86b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-16684317178585529807929 : Int) * (173211851021719319328878043417372985940918262443668598476230667426463378059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2889921461536269192433041246709492510912454786422551342446689637881663955107798575988638782829811 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH2) = N3.frac (-2889921461536269192433041246709492510912454786422551342446689637881663955107798575988638782829811) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2889921461536269192433041246709492510912454786422551342446689637881663955107798575988638782829811 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349547939465413894402745540271266606398533791402425155698815175652784590798697892177800105561705229 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH2)) = N3.frac (349547939465413894402745540271266606398533791402425155698815175652784590798697892177800105561705229) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349547939465413894402745540271266606398533791402425155698815175652784590798697892177800105561705229 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349547939465413894402745540271266606398533791402425155698815175652784590798697892177800105561705229 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH2)) = q11EdgeS003G000082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P04AtanDown ^ 2) 1 4 q11EdgeS003G000082P04AtanH2 q11EdgeS003G000082P04AtanH1 q11EdgeS003G000082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_25757416884b39c9 : q11EdgeS003G000082P04AtanH0 = N3.frac (1272381720961857771966559223157051966087886249329954602981784236705268606416967130000535615304684690222267645177115924260379) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanH0_exact : hsum (-q11EdgeS003G000082P04AtanDown ^ 2) 0 6 = q11EdgeS003G000082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129167786923 : Int) * (-129167786923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P04AtanDown ^ 2) = (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) := pow_two q11EdgeS003G000082P04AtanDown
  have hBridge8 : (q11EdgeS003G000082P04AtanDown ^ 2) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P04AtanDown ^ 2)) = N3.frac (-16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P04AtanH0 = N3.frac (1272381720961857771966559223157051966087886249329954602981784236705268606416967130000535615304684690222267645177115924260379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25757416884b39c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P04AtanH1 = N3.frac (349547939465413894402745540271266606398533791402425155698815175652784590798697892177800105561705229) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e6d5ed7548f677c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-16684317178585529807929 : Int) * (349547939465413894402745540271266606398533791402425155698815175652784590798697892177800105561705229 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5831968691161979913120766984438911705318118120511035869392144782351966481369261341138834568983536338504424949394084960741 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH1) = N3.frac (-5831968691161979913120766984438911705318118120511035869392144782351966481369261341138834568983536338504424949394084960741) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5831968691161979913120766984438911705318118120511035869392144782351966481369261341138834568983536338504424949394084960741 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1272381720961857771966559223157051966087886249329954602981784236705268606416967130000535615304684690222267645177115924260379 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH1)) = N3.frac (1272381720961857771966559223157051966087886249329954602981784236705268606416967130000535615304684690222267645177115924260379) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1272381720961857771966559223157051966087886249329954602981784236705268606416967130000535615304684690222267645177115924260379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1272381720961857771966559223157051966087886249329954602981784236705268606416967130000535615304684690222267645177115924260379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P04AtanDown ^ 2)) * q11EdgeS003G000082P04AtanH1)) = q11EdgeS003G000082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P04AtanDown ^ 2) 0 5 q11EdgeS003G000082P04AtanH1 q11EdgeS003G000082P04AtanH0 q11EdgeS003G000082P04AtanH1_exact hBridge33
theorem q11EdgeS003G000082P04AtanP0_exact : (q11EdgeS003G000082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G000082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f9f5143f24f3f70e : q11EdgeS003G000082P04AtanP1 = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanP1_exact : (q11EdgeS003G000082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G000082P04AtanP1 = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9f5143f24f3f70e
  have hBridge2 : q11EdgeS003G000082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129167786923 : Int) * (-129167786923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P04AtanDown ^ 2) = (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) := pow_two q11EdgeS003G000082P04AtanDown
  have hBridge10 : (q11EdgeS003G000082P04AtanDown ^ 2) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16684317178585529807929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P04AtanP0 * (q11EdgeS003G000082P04AtanDown ^ 2)) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16684317178585529807929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16684317178585529807929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P04AtanP0 * (q11EdgeS003G000082P04AtanDown ^ 2)) = q11EdgeS003G000082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P04AtanDown ^ 2) 0 q11EdgeS003G000082P04AtanP0 q11EdgeS003G000082P04AtanP1 q11EdgeS003G000082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_993f8c6bec0668da : q11EdgeS003G000082P04AtanP2 = N3.frac (278366439715644213749664555764697371631269041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanP2_exact : (q11EdgeS003G000082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G000082P04AtanP2 = N3.frac (278366439715644213749664555764697371631269041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_993f8c6bec0668da
  have hBridge2 : q11EdgeS003G000082P04AtanP1 = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9f5143f24f3f70e
  have hBridge3 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129167786923 : Int) * (-129167786923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P04AtanDown ^ 2) = (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) := pow_two q11EdgeS003G000082P04AtanDown
  have hBridge10 : (q11EdgeS003G000082P04AtanDown ^ 2) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16684317178585529807929 : Int) * (16684317178585529807929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (278366439715644213749664555764697371631269041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P04AtanP1 * (q11EdgeS003G000082P04AtanDown ^ 2)) = N3.frac (278366439715644213749664555764697371631269041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278366439715644213749664555764697371631269041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (278366439715644213749664555764697371631269041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P04AtanP1 * (q11EdgeS003G000082P04AtanDown ^ 2)) = q11EdgeS003G000082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P04AtanDown ^ 2) 1 q11EdgeS003G000082P04AtanP1 q11EdgeS003G000082P04AtanP2 q11EdgeS003G000082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9f5fdb8200e4afdd : q11EdgeS003G000082P04AtanP3 = N3.frac (4644353972089416038780412853336020591704114304425954392987254026089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanP3_exact : (q11EdgeS003G000082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G000082P04AtanP3 = N3.frac (4644353972089416038780412853336020591704114304425954392987254026089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f5fdb8200e4afdd
  have hBridge2 : q11EdgeS003G000082P04AtanP2 = N3.frac (278366439715644213749664555764697371631269041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_993f8c6bec0668da
  have hBridge3 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129167786923 : Int) * (-129167786923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P04AtanDown ^ 2) = (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) := pow_two q11EdgeS003G000082P04AtanDown
  have hBridge10 : (q11EdgeS003G000082P04AtanDown ^ 2) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (278366439715644213749664555764697371631269041 : Int) * (16684317178585529807929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4644353972089416038780412853336020591704114304425954392987254026089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P04AtanP2 * (q11EdgeS003G000082P04AtanDown ^ 2)) = N3.frac (4644353972089416038780412853336020591704114304425954392987254026089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4644353972089416038780412853336020591704114304425954392987254026089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4644353972089416038780412853336020591704114304425954392987254026089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P04AtanP2 * (q11EdgeS003G000082P04AtanDown ^ 2)) = q11EdgeS003G000082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P04AtanDown ^ 2) 2 q11EdgeS003G000082P04AtanP2 q11EdgeS003G000082P04AtanP3 q11EdgeS003G000082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cdf9c66b3c5c37e1 : q11EdgeS003G000082P04AtanP4 = N3.frac (77487874759963384257044560338847030117751841566567171287431395592854703491283024125059681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanP4_exact : (q11EdgeS003G000082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G000082P04AtanP4 = N3.frac (77487874759963384257044560338847030117751841566567171287431395592854703491283024125059681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cdf9c66b3c5c37e1
  have hBridge2 : q11EdgeS003G000082P04AtanP3 = N3.frac (4644353972089416038780412853336020591704114304425954392987254026089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f5fdb8200e4afdd
  have hBridge3 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129167786923 : Int) * (-129167786923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P04AtanDown ^ 2) = (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) := pow_two q11EdgeS003G000082P04AtanDown
  have hBridge10 : (q11EdgeS003G000082P04AtanDown ^ 2) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4644353972089416038780412853336020591704114304425954392987254026089 : Int) * (16684317178585529807929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (77487874759963384257044560338847030117751841566567171287431395592854703491283024125059681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P04AtanP3 * (q11EdgeS003G000082P04AtanDown ^ 2)) = N3.frac (77487874759963384257044560338847030117751841566567171287431395592854703491283024125059681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77487874759963384257044560338847030117751841566567171287431395592854703491283024125059681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (77487874759963384257044560338847030117751841566567171287431395592854703491283024125059681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P04AtanP3 * (q11EdgeS003G000082P04AtanDown ^ 2)) = q11EdgeS003G000082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P04AtanDown ^ 2) 3 q11EdgeS003G000082P04AtanP3 q11EdgeS003G000082P04AtanP4 q11EdgeS003G000082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1dadeea60b66d8e6 : q11EdgeS003G000082P04AtanP5 = N3.frac (1292832279989741179035851092935983129088289765692370400447518123258185772230958564289576850825224686291592010649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanP5_exact : (q11EdgeS003G000082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G000082P04AtanP5 = N3.frac (1292832279989741179035851092935983129088289765692370400447518123258185772230958564289576850825224686291592010649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1dadeea60b66d8e6
  have hBridge2 : q11EdgeS003G000082P04AtanP4 = N3.frac (77487874759963384257044560338847030117751841566567171287431395592854703491283024125059681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cdf9c66b3c5c37e1
  have hBridge3 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129167786923 : Int) * (-129167786923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P04AtanDown ^ 2) = (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) := pow_two q11EdgeS003G000082P04AtanDown
  have hBridge10 : (q11EdgeS003G000082P04AtanDown ^ 2) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77487874759963384257044560338847030117751841566567171287431395592854703491283024125059681 : Int) * (16684317178585529807929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1292832279989741179035851092935983129088289765692370400447518123258185772230958564289576850825224686291592010649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P04AtanP4 * (q11EdgeS003G000082P04AtanDown ^ 2)) = N3.frac (1292832279989741179035851092935983129088289765692370400447518123258185772230958564289576850825224686291592010649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1292832279989741179035851092935983129088289765692370400447518123258185772230958564289576850825224686291592010649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1292832279989741179035851092935983129088289765692370400447518123258185772230958564289576850825224686291592010649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P04AtanP4 * (q11EdgeS003G000082P04AtanDown ^ 2)) = q11EdgeS003G000082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P04AtanDown ^ 2) 4 q11EdgeS003G000082P04AtanP4 q11EdgeS003G000082P04AtanP5 q11EdgeS003G000082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad9f1b54f7d7a2c2 : q11EdgeS003G000082P04AtanP6 = N3.frac (21570023818062736253748628170373181666817795346650661255114215565617630311104289420474198128550473241004848195951254777804939892635921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanP6_exact : (q11EdgeS003G000082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G000082P04AtanP6 = N3.frac (21570023818062736253748628170373181666817795346650661255114215565617630311104289420474198128550473241004848195951254777804939892635921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad9f1b54f7d7a2c2
  have hBridge2 : q11EdgeS003G000082P04AtanP5 = N3.frac (1292832279989741179035851092935983129088289765692370400447518123258185772230958564289576850825224686291592010649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1dadeea60b66d8e6
  have hBridge3 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129167786923 : Int) * (-129167786923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16684317178585529807929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P04AtanDown ^ 2) = (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanDown) := pow_two q11EdgeS003G000082P04AtanDown
  have hBridge10 : (q11EdgeS003G000082P04AtanDown ^ 2) = N3.frac (16684317178585529807929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1292832279989741179035851092935983129088289765692370400447518123258185772230958564289576850825224686291592010649 : Int) * (16684317178585529807929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (21570023818062736253748628170373181666817795346650661255114215565617630311104289420474198128550473241004848195951254777804939892635921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P04AtanP5 * (q11EdgeS003G000082P04AtanDown ^ 2)) = N3.frac (21570023818062736253748628170373181666817795346650661255114215565617630311104289420474198128550473241004848195951254777804939892635921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21570023818062736253748628170373181666817795346650661255114215565617630311104289420474198128550473241004848195951254777804939892635921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (21570023818062736253748628170373181666817795346650661255114215565617630311104289420474198128550473241004848195951254777804939892635921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P04AtanP5 * (q11EdgeS003G000082P04AtanDown ^ 2)) = q11EdgeS003G000082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P04AtanDown ^ 2) 5 q11EdgeS003G000082P04AtanP5 q11EdgeS003G000082P04AtanP6 q11EdgeS003G000082P04AtanP5_exact hBridge19
def q11EdgeS003G000082P04AtanSeries : QI := ⟨((-2582941948602730496582515762494638204953922194708260073707863548967822996905280956268469749644926519444034833308463357794022189017072849131624247503467353755381 : Rat) / (6435 * 2 ^ 520)), ((-2582941948579883753943181345674977782217323994244544084600701674012673853577285781012216821873324166637108248512509393308653190696590987164276296438382954000651 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G000082P04AtanShifted : QI := ⟨((269701095486712077871622017770944915128443971215488822650749349865011836042879167483724230790348309947006829613399986708247431438487243767040273946642555661501376856451585307 : Rat) / (613689422607421875 * 2 ^ 520)), ((269701095488890913042702548868605065299009264728386767526494235415660650591128273663544472542664429093576582886754557530643509556266597985410409354840204316216334462963018469 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G000082P04AtanPositive : QI := ⟨((3039066472862608648382007255112166142833766851547602740743188954108998942863829105280542091414462335404520106541510170242246378366552272787032986642104787704281511213057840411 : Rat) / (613689422607421875 * 2 ^ 520)), ((3039066472864787483563619920490732129471099582910043485891190885442791318372240701437211643656710494931426781336923337690275434390512051533875278573238822611145553357088090853 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G000082P04AtanValue : QI := ⟨((1586330384409 : Rat) / 1099511627776), ((1586330384411 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d9da976e8d0d4608 : q11EdgeS003G000082P04AtanSeries.lo = N3.frac (-2582941948602730496582515762494638204953922194708260073707863548967822996905280956268469749644926519444034833308463357794022189017072849131624247503467353755381) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb029ad25ccbb30b : q11EdgeS003G000082P04AtanSeries.hi = N3.frac (-2582941948579883753943181345674977782217323994244544084600701674012673853577285781012216821873324166637108248512509393308653190696590987164276296438382954000651) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanSeries_exact : atser q11EdgeS003G000082P04AtanRatio = q11EdgeS003G000082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082P04AtanRatio q11EdgeS003G000082P04AtanDown q11EdgeS003G000082P04AtanUp q11EdgeS003G000082P04AtanH0 q11EdgeS003G000082P04AtanP6 q11EdgeS003G000082P04AtanSeries
    q11EdgeS003G000082P04AtanDown_exact q11EdgeS003G000082P04AtanUp_exact q11EdgeS003G000082P04AtanH0_exact q11EdgeS003G000082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P04AtanDown = N3.frac (-129167786923) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082P04AtanUp = N3.frac (-64583893461) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G000082P04AtanH0 = N3.frac (1272381720961857771966559223157051966087886249329954602981784236705268606416967130000535615304684690222267645177115924260379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25757416884b39c9
  have hBridge7 : q11EdgeS003G000082P04AtanP6 = N3.frac (21570023818062736253748628170373181666817795346650661255114215565617630311104289420474198128550473241004848195951254777804939892635921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad9f1b54f7d7a2c2
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-129167786923 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129167786922 rfl
  have hBridge11 : q11EdgeS003G000082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-129167786923 : Int) * (1272381720961857771966559223157051966087886249329954602981784236705268606416967130000535615304684690222267645177115924260379 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-164350731017921287299608044418210495720478312944913227679214166737106330905147960739804025233548209790330128702114678300534841043223817 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanH0) = N3.frac (-164350731017921287299608044418210495720478312944913227679214166737106330905147960739804025233548209790330128702114678300534841043223817) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G000082P04AtanDown) = N3.frac (129167786923) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-129167786923) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (129167786923 : Int) * (21570023818062736253748628170373181666817795346650661255114215565617630311104289420474198128550473241004848195951254777804939892635921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2786152240455562435070550063514318470933090968800793534717644740207987996916905056695134377487892890444927458184592628433994185708819140543861083 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G000082P04AtanDown) * q11EdgeS003G000082P04AtanP6) = N3.frac (2786152240455562435070550063514318470933090968800793534717644740207987996916905056695134377487892890444927458184592628433994185708819140543861083) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2786152240455562435070550063514318470933090968800793534717644740207987996916905056695134377487892890444927458184592628433994185708819140543861083 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2786152240455562435070550063514318470933090968800793534717644740207987996916905056695134377487892890444927458184592628433994185708819140543861083 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G000082P04AtanDown) * q11EdgeS003G000082P04AtanP6) / (13 : Rat)) = N3.frac (2786152240455562435070550063514318470933090968800793534717644740207987996916905056695134377487892890444927458184592628433994185708819140543861083) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-164350731017921287299608044418210495720478312944913227679214166737106330905147960739804025233548209790330128702114678300534841043223817 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2786152240455562435070550063514318470933090968800793534717644740207987996916905056695134377487892890444927458184592628433994185708819140543861083 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2582941948602730496582515762494638204953922194708260073707863548967822996905280956268469749644926519444034833308463357794022189017072849131624247503467353755381 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanH0) - (((-q11EdgeS003G000082P04AtanDown) * q11EdgeS003G000082P04AtanP6) / (13 : Rat))) = N3.frac (-2582941948602730496582515762494638204953922194708260073707863548967822996905280956268469749644926519444034833308463357794022189017072849131624247503467353755381) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-164350731017921287299608044418210495720478312944913227679214166737106330905147960739804025233548209790330128702114678300534841043223817 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2786152240455562435070550063514318470933090968800793534717644740207987996916905056695134377487892890444927458184592628433994185708819140543861083 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2582941948599972205864464755683918360391043019422036313648750763368452528612475048151522013638798336410321819346922879610419442314923194887772516554328931283211 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanH0) + (((-q11EdgeS003G000082P04AtanDown) * q11EdgeS003G000082P04AtanP6) / (13 : Rat))) = N3.frac (-2582941948599972205864464755683918360391043019422036313648750763368452528612475048151522013638798336410321819346922879610419442314923194887772516554328931283211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-64583893461 : Int) * 1099511627776 - (-129167786923 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G000082P04AtanUp - q11EdgeS003G000082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-2582941948599972205864464755683918360391043019422036313648750763368452528612475048151522013638798336410321819346922879610419442314923194887772516554328931283211 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2582941948579883753943181345674977782217323994244544084600701674012673853577285781012216821873324166637108248512509393308653190696590987164276296438382954000651 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanH0) + (((-q11EdgeS003G000082P04AtanDown) * q11EdgeS003G000082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P04AtanUp - q11EdgeS003G000082P04AtanDown)) = N3.frac (-2582941948579883753943181345674977782217323994244544084600701674012673853577285781012216821873324166637108248512509393308653190696590987164276296438382954000651) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G000082P04AtanSeries.lo = N3.frac (-2582941948602730496582515762494638204953922194708260073707863548967822996905280956268469749644926519444034833308463357794022189017072849131624247503467353755381) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9da976e8d0d4608
  have hBridge53 : q11EdgeS003G000082P04AtanSeries.hi = N3.frac (-2582941948579883753943181345674977782217323994244544084600701674012673853577285781012216821873324166637108248512509393308653190696590987164276296438382954000651) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb029ad25ccbb30b
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-2582941948602730496582515762494638204953922194708260073707863548967822996905280956268469749644926519444034833308463357794022189017072849131624247503467353755381 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2582941948602730496582515762494638204953922194708260073707863548967822996905280956268469749644926519444034833308463357794022189017072849131624247503467353755381 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanH0) - (((-q11EdgeS003G000082P04AtanDown) * q11EdgeS003G000082P04AtanP6) / (13 : Rat))) = q11EdgeS003G000082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-2582941948579883753943181345674977782217323994244544084600701674012673853577285781012216821873324166637108248512509393308653190696590987164276296438382954000651 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2582941948579883753943181345674977782217323994244544084600701674012673853577285781012216821873324166637108248512509393308653190696590987164276296438382954000651 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G000082P04AtanDown * q11EdgeS003G000082P04AtanH0) + (((-q11EdgeS003G000082P04AtanDown) * q11EdgeS003G000082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P04AtanUp - q11EdgeS003G000082P04AtanDown)) = q11EdgeS003G000082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f7344927d931a133 : q11EdgeS003G000082P04AtanShifted.lo = N3.frac (269701095486712077871622017770944915128443971215488822650749349865011836042879167483724230790348309947006829613399986708247431438487243767040273946642555661501376856451585307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dede0fb14ce0019b : q11EdgeS003G000082P04AtanShifted.hi = N3.frac (269701095488890913042702548868605065299009264728386767526494235415660650591128273663544472542664429093576582886754557530643509556266597985410409354840204316216334462963018469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanShifted_exact : atanS q11EdgeS003G000082P04AtanReduced = q11EdgeS003G000082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082P04AtanReduced q11EdgeS003G000082P04AtanRatio q11EdgeS003G000082P04AtanIndex q11EdgeS003G000082P04AtanSeries q11EdgeS003G000082P04AtanShifted
    q11EdgeS003G000082P04AtanIndex_exact q11EdgeS003G000082P04AtanRatio_exact q11EdgeS003G000082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G000082P04AtanSeries.lo = N3.frac (-2582941948602730496582515762494638204953922194708260073707863548967822996905280956268469749644926519444034833308463357794022189017072849131624247503467353755381) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9da976e8d0d4608
  have hBridge9 : q11EdgeS003G000082P04AtanSeries.hi = N3.frac (-2582941948579883753943181345674977782217323994244544084600701674012673853577285781012216821873324166637108248512509393308653190696590987164276296438382954000651) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb029ad25ccbb30b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2582941948602730496582515762494638204953922194708260073707863548967822996905280956268469749644926519444034833308463357794022189017072849131624247503467353755381 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (269701095486712077871622017770944915128443971215488822650749349865011836042879167483724230790348309947006829613399986708247431438487243767040273946642555661501376856451585307 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G000082P04AtanSeries.lo) = N3.frac (269701095486712077871622017770944915128443971215488822650749349865011836042879167483724230790348309947006829613399986708247431438487243767040273946642555661501376856451585307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2582941948579883753943181345674977782217323994244544084600701674012673853577285781012216821873324166637108248512509393308653190696590987164276296438382954000651 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (269701095488890913042702548868605065299009264728386767526494235415660650591128273663544472542664429093576582886754557530643509556266597985410409354840204316216334462963018469 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G000082P04AtanSeries.hi) = N3.frac (269701095488890913042702548868605065299009264728386767526494235415660650591128273663544472542664429093576582886754557530643509556266597985410409354840204316216334462963018469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G000082P04AtanShifted.lo = N3.frac (269701095486712077871622017770944915128443971215488822650749349865011836042879167483724230790348309947006829613399986708247431438487243767040273946642555661501376856451585307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7344927d931a133
  have hBridge21 : q11EdgeS003G000082P04AtanShifted.hi = N3.frac (269701095488890913042702548868605065299009264728386767526494235415660650591128273663544472542664429093576582886754557530643509556266597985410409354840204316216334462963018469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dede0fb14ce0019b
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (269701095486712077871622017770944915128443971215488822650749349865011836042879167483724230790348309947006829613399986708247431438487243767040273946642555661501376856451585307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (269701095486712077871622017770944915128443971215488822650749349865011836042879167483724230790348309947006829613399986708247431438487243767040273946642555661501376856451585307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G000082P04AtanSeries.lo) = q11EdgeS003G000082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (269701095488890913042702548868605065299009264728386767526494235415660650591128273663544472542664429093576582886754557530643509556266597985410409354840204316216334462963018469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (269701095488890913042702548868605065299009264728386767526494235415660650591128273663544472542664429093576582886754557530643509556266597985410409354840204316216334462963018469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G000082P04AtanSeries.hi) = q11EdgeS003G000082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G000082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3aacfde426bd9838 : q11EdgeS003G000082P04AtanPositive.lo = N3.frac (3039066472862608648382007255112166142833766851547602740743188954108998942863829105280542091414462335404520106541510170242246378366552272787032986642104787704281511213057840411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c79701a9de896c8 : q11EdgeS003G000082P04AtanPositive.hi = N3.frac (3039066472864787483563619920490732129471099582910043485891190885442791318372240701437211643656710494931426781336923337690275434390512051533875278573238822611145553357088090853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P04AtanPositive_exact : atanP q11EdgeS003G000082P04AtanMagnitude = q11EdgeS003G000082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082P04AtanMagnitude q11EdgeS003G000082P04AtanReduced q11EdgeS003G000082P04AtanShifted q11EdgeS003G000082P04AtanPositive
    q11EdgeS003G000082P04AtanReduced_exact q11EdgeS003G000082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P04AtanMagnitude = N3.frac (8243332950713298008299) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (1 : Int) * 1061259268550000000000 < (8243332950713298008299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7182073682163298008298 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082P04AtanShifted.lo = N3.frac (269701095486712077871622017770944915128443971215488822650749349865011836042879167483724230790348309947006829613399986708247431438487243767040273946642555661501376856451585307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7344927d931a133
  have hBridge24 : q11EdgeS003G000082P04AtanShifted.hi = N3.frac (269701095488890913042702548868605065299009264728386767526494235415660650591128273663544472542664429093576582886754557530643509556266597985410409354840204316216334462963018469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dede0fb14ce0019b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (269701095488890913042702548868605065299009264728386767526494235415660650591128273663544472542664429093576582886754557530643509556266597985410409354840204316216334462963018469 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3039066472862608648382007255112166142833766851547602740743188954108998942863829105280542091414462335404520106541510170242246378366552272787032986642104787704281511213057840411 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P04AtanShifted.hi) = N3.frac (3039066472862608648382007255112166142833766851547602740743188954108998942863829105280542091414462335404520106541510170242246378366552272787032986642104787704281511213057840411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (269701095486712077871622017770944915128443971215488822650749349865011836042879167483724230790348309947006829613399986708247431438487243767040273946642555661501376856451585307 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3039066472864787483563619920490732129471099582910043485891190885442791318372240701437211643656710494931426781336923337690275434390512051533875278573238822611145553357088090853 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P04AtanShifted.lo) = N3.frac (3039066472864787483563619920490732129471099582910043485891190885442791318372240701437211643656710494931426781336923337690275434390512051533875278573238822611145553357088090853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082P04AtanPositive.lo = N3.frac (3039066472862608648382007255112166142833766851547602740743188954108998942863829105280542091414462335404520106541510170242246378366552272787032986642104787704281511213057840411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aacfde426bd9838
  have hBridge46 : q11EdgeS003G000082P04AtanPositive.hi = N3.frac (3039066472864787483563619920490732129471099582910043485891190885442791318372240701437211643656710494931426781336923337690275434390512051533875278573238822611145553357088090853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c79701a9de896c8
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (3039066472862608648382007255112166142833766851547602740743188954108998942863829105280542091414462335404520106541510170242246378366552272787032986642104787704281511213057840411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3039066472862608648382007255112166142833766851547602740743188954108998942863829105280542091414462335404520106541510170242246378366552272787032986642104787704281511213057840411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P04AtanShifted.hi) = q11EdgeS003G000082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (3039066472864787483563619920490732129471099582910043485891190885442791318372240701437211643656710494931426781336923337690275434390512051533875278573238822611145553357088090853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3039066472864787483563619920490732129471099582910043485891190885442791318372240701437211643656710494931426781336923337690275434390512051533875278573238822611145553357088090853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P04AtanShifted.lo) = q11EdgeS003G000082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082P04AtanValue_exact : atanI q11EdgeS003G000082P04AtanArgument = q11EdgeS003G000082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082P04AtanArgument q11EdgeS003G000082P04AtanMagnitude q11EdgeS003G000082P04AtanPositive q11EdgeS003G000082P04AtanValue
    q11EdgeS003G000082P04AtanMagnitude_exact q11EdgeS003G000082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P04AtanArgument = N3.frac (8243332950713298008299) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (0 : Int) * 1061259268550000000000 ≤ (8243332950713298008299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8243332950713298008299 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P04AtanPositive.lo = N3.frac (3039066472862608648382007255112166142833766851547602740743188954108998942863829105280542091414462335404520106541510170242246378366552272787032986642104787704281511213057840411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aacfde426bd9838
  have hBridge10 : q11EdgeS003G000082P04AtanPositive.hi = N3.frac (3039066472864787483563619920490732129471099582910043485891190885442791318372240701437211643656710494931426781336923337690275434390512051533875278573238822611145553357088090853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c79701a9de896c8
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1586330384409 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (3039066472862608648382007255112166142833766851547602740743188954108998942863829105280542091414462335404520106541510170242246378366552272787032986642104787704281511213057840411 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1321295176380018244770161010944449276207732151605030901933147365974010494178655466223085035779956799857437163901467224069795680071011972334819696811117014410422456737842855936 rfl
  have hInt13 : (3039066472862608648382007255112166142833766851547602740743188954108998942863829105280542091414462335404520106541510170242246378366552272787032986642104787704281511213057840411 : Int) * 1099511627776 < ((1586330384409 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 785131679801149048583326558964110778243677005023681290099350629395851603807752609844299268631762525269158417334617681624635624516265278094997210692646441589577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G000082P04AtanPositive.lo) = N3.frac (1586330384409) 1099511627776 := root129_rdn_cert (1586330384409 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1586330384411 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (3039066472864787483563619920490732129471099582910043485891190885442791318372240701437211643656710494931426781336923337690275434390512051533875278573238822611145553357088090853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1610522937389409246541760669277065252997672921002296264710482961075618066606332294967045290537517549075045101911865590224079162577112543064776003388241091716188161206206332927 rfl
  have hInt17 : (3039066472864787483563619920490732129471099582910043485891190885442791318372240701437211643656710494931426781336923337690275434390512051533875278573238822611145553357088090853 : Int) * 1099511627776 ≤ (1586330384411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 495903918791758046811726900631494801453736235626415927322015034294244031380075781100339013874201776051550479324219315470352142010164707365040904115522364283811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G000082P04AtanPositive.hi) = N3.frac (1586330384411) 1099511627776 := root129_rup_cert (1586330384411 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082P04AtanValue.lo = N3.frac (1586330384409) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G000082P04AtanValue.hi = N3.frac (1586330384411) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1586330384409 : Int) * 1099511627776 = (1586330384409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082P04AtanPositive.lo) = q11EdgeS003G000082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1586330384411 : Int) * 1099511627776 = (1586330384411 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082P04AtanPositive.hi) = q11EdgeS003G000082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082P04 : EV := ⟨⟨((-282735846589 : Rat) / 549755813888), ((-565471691479 : Rat) / 1099511627776)⟩, ⟨((1098702426913 : Rat) / 2199023255552), ((549351214495 : Rat) / 1099511627776)⟩, ⟨((1586330384409 : Rat) / 1099511627776), ((1586330384411 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G000082P04AtU_exact : edge q11EdgeS003G000082P04U q11EdgeS003G000082Y = q11EdgeS003G000082P04 := by
  refine q11Edge082_exact q11EdgeS003G000082P04U q11EdgeS003G000082Y q11EdgeS003G000082P04LogArgument q11EdgeS003G000082P04AtanArgument q11EdgeS003G000082P04LogValue q11EdgeS003G000082P04AtanValue q11EdgeS003G000082P04
    q11EdgeS003G000082P04LogArgument_exact q11EdgeS003G000082P04AtanArgument_exact q11EdgeS003G000082P04LogValue_exact q11EdgeS003G000082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P04U = N3.frac (8243332950713298008299) (5042953842797936005000) := rfl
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
  have hInt18 : (0 : Int) * 5042953842797936005000 ≤ (8243332950713298008299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8243332950713298008299 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082P04LogValue.lo = N3.frac (1098702426913) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G000082P04LogValue.hi = N3.frac (549351214495) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1098702426913 : Int) * (2199023255552 : Int) = (1098702426913 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.lo) = N3.frac (1098702426913) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (549351214495 : Int) * (1099511627776 : Int) = (549351214495 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.hi) = N3.frac (549351214495) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082P04AtanValue.lo = N3.frac (1586330384409) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G000082P04AtanValue.hi = N3.frac (1586330384411) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1098702426913 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1100320828639 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1100320828639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8243332950713298008299 : Int) * (-1100320828639 : Int) * (11089572776987986062221256949760000 : Int) = (-9070310943076029010608103978875061 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9070310943076029010608103978875061) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (1586330384409 : Int) * (8663728732021864111110356992 : Int) = (2630480974119586975057734375 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082P04AtanValue.lo) = N3.frac (2630480974119586975057734375) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9070310943076029010608103978875061 : Int) * 8663728732021864111110356992 + (2630480974119586975057734375 : Int) * 11089572776987986062221256949760000) * (11089572776987986062221256949760000 : Int) = (-5703295296202957682534203978875061 : Int) * 11089572776987986062221256949760000 * 8663728732021864111110356992 := rfl
  have hBridge57 : ((q11EdgeS003G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P04AtanValue.lo)) = N3.frac (-5703295296202957682534203978875061) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((549351214495 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-550160413281 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.hi) - (1 : Rat)) = N3.frac (-550160413281) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8243332950713298008299 : Int) * (-550160413281 : Int) * (5544786388493993031110628474880000 : Int) = (-4535155462977313235988292007819019 : Int) * 5042953842797936005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4535155462977313235988292007819019) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (1586330384411 : Int) * (8663728732021864111110356992 : Int) = (2630480974122903410271953125 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082P04AtanValue.hi) = N3.frac (2630480974122903410271953125) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4535155462977313235988292007819019 : Int) * 8663728732021864111110356992 + (2630480974122903410271953125 : Int) * 5544786388493993031110628474880000) * (5544786388493993031110628474880000 : Int) = (-2851647639538655053414242007819019 : Int) * 5544786388493993031110628474880000 * 8663728732021864111110356992 := rfl
  have hBridge77 : ((q11EdgeS003G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P04AtanValue.hi)) = N3.frac (-2851647639538655053414242007819019) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11089572776987986062221256949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-565471693178 : Int) * 11089572776987986062221256949760000 ≤ (-5703295296202957682534203978875061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8733799979691765434852643295985664 rfl
  have hInt80 : (-5703295296202957682534203978875061 : Int) * 1099511627776 < ((-565471693178 : Int)+1) * 11089572776987986062221256949760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2355772797296220627368613653774335 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P04AtanValue.lo))) = N3.frac (-565471693178) 1099511627776 := root129_rdn_cert (-565471693178 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5544786388493993031110628474880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-565471691479 : Int)-1) * 5544786388493993031110628474880000 < (-2851647639538655053414242007819019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4243933668197890257958189720928255 rfl
  have hInt84 : (-2851647639538655053414242007819019 : Int) * 1099511627776 ≤ (-565471691479 : Int) * 5544786388493993031110628474880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1300852720296102773152438753951744 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P04AtanValue.hi))) = N3.frac (-565471691479) 1099511627776 := root129_rup_cert (-565471691479 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082P04.g.lo = N3.frac (-282735846589) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-565471693178 : Int) * 549755813888 = (-282735846589 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P04AtanValue.lo))) = q11EdgeS003G000082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082P04.g.hi = N3.frac (-565471691479) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-565471691479 : Int) * 1099511627776 = (-565471691479 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P04AtanValue.hi))) = q11EdgeS003G000082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082P04.l.lo = N3.frac (1098702426913) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1098702426913 : Int) * 2199023255552 = (1098702426913 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.lo) = q11EdgeS003G000082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082P04.l.hi = N3.frac (549351214495) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (549351214495 : Int) * 1099511627776 = (549351214495 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P04LogValue.hi) = q11EdgeS003G000082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082P04.a.lo = N3.frac (1586330384409) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1586330384409 : Int) * 1099511627776 = (1586330384409 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G000082P04AtanValue.lo = q11EdgeS003G000082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082P04.a.hi = N3.frac (1586330384411) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1586330384411 : Int) * 1099511627776 = (1586330384411 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G000082P04AtanValue.hi = q11EdgeS003G000082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082P04_exact : edge (q11EdgeS003G000082X - pinnedEdge 4) q11EdgeS003G000082Y = q11EdgeS003G000082P04 := by
  rw [q11EdgeS003G000082P04U_exact]
  exact q11EdgeS003G000082P04AtU_exact

end Li2Lean.P0.Q11Data
end
