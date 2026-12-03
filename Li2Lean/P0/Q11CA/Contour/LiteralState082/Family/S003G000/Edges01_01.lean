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
def q11EdgeS003G000082P01U : Rat := ((5067220320881262005087 : Rat) / 2521476921398968002500)
def q11EdgeS003G000082P01LogArgument : Rat := ((25958289589122820134393827257289959613877569 : Rat) / 6357845865147617462201616072018840006250000)
def q11EdgeS003G000082P01AtanArgument : Rat := ((5067220320881262005087 : Rat) / 530629634275000000000)
theorem q11EdgeS003G000082P01U_exact : q11EdgeS003G000082X - pinnedEdge 1 = q11EdgeS003G000082P01U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 32 - (12 : Int) * 5042953842797936005000) * (2521476921398968002500 : Int) = (5067220320881262005087 : Int) * 5042953842797936005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G000082X - pinnedEdge 1) = N3.frac (5067220320881262005087) (2521476921398968002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082P01U = N3.frac (5067220320881262005087) (2521476921398968002500) := rfl
  have hInt9 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5067220320881262005087 : Int) * 2521476921398968002500 = (5067220320881262005087 : Int) * 2521476921398968002500 := rfl
  have hBridge12 : (q11EdgeS003G000082X - pinnedEdge 1) = q11EdgeS003G000082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082P01LogArgument_exact : q11EdgeS003G000082P01U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082P01LogArgument := by
  have hBridge1 : q11EdgeS003G000082P01U = N3.frac (5067220320881262005087) (2521476921398968002500) := rfl
  have hInt2 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5067220320881262005087 : Int) * (5067220320881262005087 : Int) * (6357845865147617462201616072018840006250000 : Int) = (25676721780351999879618202257289959613877569 : Int) * 2521476921398968002500 * 2521476921398968002500 := rfl
  have hBridge6 : (q11EdgeS003G000082P01U * q11EdgeS003G000082P01U) = N3.frac (25676721780351999879618202257289959613877569) (6357845865147617462201616072018840006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01U ^ 2) = (q11EdgeS003G000082P01U * q11EdgeS003G000082P01U) := pow_two q11EdgeS003G000082P01U
  have hBridge8 : (q11EdgeS003G000082P01U ^ 2) = N3.frac (25676721780351999879618202257289959613877569) (6357845865147617462201616072018840006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt10 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (212251853710000000 : Int) * (212251853710000000 : Int) * (1017255338423618793952258571523014401 : Int) = (45050849403331240764100000000000000 : Int) * 1008590768559587201 * 1008590768559587201 := rfl
  have hBridge14 : (q11EdgeS003G000082Y * q11EdgeS003G000082Y) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G000082Y ^ 2) = (q11EdgeS003G000082Y * q11EdgeS003G000082Y) := pow_two q11EdgeS003G000082Y
  have hBridge16 : (q11EdgeS003G000082Y ^ 2) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := hBridge15.trans hBridge14
  have hInt17 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25676721780351999879618202257289959613877569 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 6357845865147617462201616072018840006250000) * (6357845865147617462201616072018840006250000 : Int) = (25958289589122820134393827257289959613877569 : Int) * 6357845865147617462201616072018840006250000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082P01U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (25958289589122820134393827257289959613877569) (6357845865147617462201616072018840006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082P01LogArgument = N3.frac (25958289589122820134393827257289959613877569) (6357845865147617462201616072018840006250000) := rfl
  have hInt23 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25958289589122820134393827257289959613877569 : Int) * 6357845865147617462201616072018840006250000 = (25958289589122820134393827257289959613877569 : Int) * 6357845865147617462201616072018840006250000 := rfl
  have hBridge26 : ((q11EdgeS003G000082P01U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082P01AtanArgument_exact : q11EdgeS003G000082P01U / q11EdgeS003G000082Y = q11EdgeS003G000082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G000082P01U = N3.frac (5067220320881262005087) (2521476921398968002500) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (530629634275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5067220320881262005087 : Int) * 1008590768559587201 * (530629634275000000000 : Int) = (5067220320881262005087 : Int) * 2521476921398968002500 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082P01U / q11EdgeS003G000082Y) = N3.frac (5067220320881262005087) (530629634275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082P01AtanArgument = N3.frac (5067220320881262005087) (530629634275000000000) := rfl
  have hInt10 : (530629634275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (530629634275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5067220320881262005087 : Int) * 530629634275000000000 = (5067220320881262005087 : Int) * 530629634275000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082P01U / q11EdgeS003G000082Y) = q11EdgeS003G000082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082P01LogK : Int := 2
def q11EdgeS003G000082P01LogDown : Rat := ((140286514911 : Rat) / 137438953472)
def q11EdgeS003G000082P01LogUp : Rat := ((1122292119289 : Rat) / 1099511627776)
def q11EdgeS003G000082P01LogY : Rat := ((2847561439 : Rat) / 277725468383)
theorem q11EdgeS003G000082P01LogK_exact : logRed q11EdgeS003G000082P01LogArgument = q11EdgeS003G000082P01LogK := by
  have hBridge1 : q11EdgeS003G000082P01LogArgument = N3.frac (25958289589122820134393827257289959613877569) (6357845865147617462201616072018840006250000) := rfl
  have hInt2 : (6357845865147617462201616072018840006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2167746413186125860773113633446731454964529 : Int) * 25958289589122820134393827257289959613877569 + (-8850637518240816539115724108259478102446247 : Int) * 6357845865147617462201616072018840006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082P01LogArgument.num = (25958289589122820134393827257289959613877569 : Int) ∧ q11EdgeS003G000082P01LogArgument.den = (6357845865147617462201616072018840006250000 : Nat) := N3.canonical hInt2 (2167746413186125860773113633446731454964529) (-8850637518240816539115724108259478102446247) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25958289589122820134393827257289959613877569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25958289589122820134393827257289959613877569 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25958289589122820134393827257289959613877569 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6357845865147617462201616072018840006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6357845865147617462201616072018840006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6357845865147617462201616072018840006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25958289589122820134393827257289959613877569 : Int) * 1 * (25431383460590469848806464288075360025000000 : Int) = (25958289589122820134393827257289959613877569 : Int) * 6357845865147617462201616072018840006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082P01LogArgument / pow2z (2 : Int)) = N3.frac (25958289589122820134393827257289959613877569) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25958289589122820134393827257289959613877569 : Int) * 3 ≤ (4 : Int) * 25431383460590469848806464288075360025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23850665074993418992044375380431561258367293 rfl
  have hBridge42 : (q11EdgeS003G000082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt45 : (2 : Int) * 25431383460590469848806464288075360025000000 ≤ (25958289589122820134393827257289959613877569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27012101846187520705568553195719158791632707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G000082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G000082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25958289589122820134393827257289959613877569 : Int) - (Nat.log2 6357845865147617462201616072018840006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G000082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G000082P01LogDown_exact : rdn (q11EdgeS003G000082P01LogArgument / pow2z q11EdgeS003G000082P01LogK) = q11EdgeS003G000082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G000082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P01LogArgument = N3.frac (25958289589122820134393827257289959613877569) (6357845865147617462201616072018840006250000) := rfl
  have hInt10 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25958289589122820134393827257289959613877569 : Int) * 1 * (25431383460590469848806464288075360025000000 : Int) = (25958289589122820134393827257289959613877569 : Int) * 6357845865147617462201616072018840006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P01LogArgument / pow2z q11EdgeS003G000082P01LogK) = N3.frac (25958289589122820134393827257289959613877569) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25431383460590469848806464288075360025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1122292119288 : Int) * 25431383460590469848806464288075360025000000 ≤ (25958289589122820134393827257289959613877569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5356355482352347491257108364979668163756544 rfl
  have hInt18 : (25958289589122820134393827257289959613877569 : Int) * 1099511627776 < ((1122292119288 : Int)+1) * 25431383460590469848806464288075360025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20075027978238122357549355923095691861243455 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082P01LogArgument / pow2z q11EdgeS003G000082P01LogK)) = N3.frac (1122292119288) 1099511627776 := root129_rdn_cert (1122292119288 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P01LogDown = N3.frac (140286514911) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122292119288 : Int) * 137438953472 = (140286514911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082P01LogArgument / pow2z q11EdgeS003G000082P01LogK)) = q11EdgeS003G000082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P01LogUp_exact : rup (q11EdgeS003G000082P01LogArgument / pow2z q11EdgeS003G000082P01LogK) = q11EdgeS003G000082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G000082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P01LogArgument = N3.frac (25958289589122820134393827257289959613877569) (6357845865147617462201616072018840006250000) := rfl
  have hInt10 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25958289589122820134393827257289959613877569 : Int) * 1 * (25431383460590469848806464288075360025000000 : Int) = (25958289589122820134393827257289959613877569 : Int) * 6357845865147617462201616072018840006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P01LogArgument / pow2z q11EdgeS003G000082P01LogK) = N3.frac (25958289589122820134393827257289959613877569) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25431383460590469848806464288075360025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1122292119289 : Int)-1) * 25431383460590469848806464288075360025000000 < (25958289589122820134393827257289959613877569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5356355482352347491257108364979668163756543 rfl
  have hInt18 : (25958289589122820134393827257289959613877569 : Int) * 1099511627776 ≤ (1122292119289 : Int) * 25431383460590469848806464288075360025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20075027978238122357549355923095691861243456 rfl
  have hBridge19 : (rup (q11EdgeS003G000082P01LogArgument / pow2z q11EdgeS003G000082P01LogK)) = N3.frac (1122292119289) 1099511627776 := root129_rup_cert (1122292119289 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P01LogUp = N3.frac (1122292119289) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122292119289 : Int) * 1099511627776 = (1122292119289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082P01LogArgument / pow2z q11EdgeS003G000082P01LogK)) = q11EdgeS003G000082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P01LogY_exact : logCoordinate q11EdgeS003G000082P01LogDown = q11EdgeS003G000082P01LogY := by
  have hBridge1 : q11EdgeS003G000082P01LogDown = N3.frac (140286514911) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((140286514911 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (2847561439 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082P01LogDown - (1 : Rat)) = N3.frac (2847561439) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((140286514911 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (277725468383 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082P01LogDown + (1 : Rat)) = N3.frac (277725468383) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2847561439 : Int) * 137438953472 * (277725468383 : Int) = (2847561439 : Int) * 137438953472 * (277725468383 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082P01LogDown - (1 : Rat)) / (q11EdgeS003G000082P01LogDown + (1 : Rat))) = N3.frac (2847561439) (277725468383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082P01LogDown = ((q11EdgeS003G000082P01LogDown - (1 : Rat)) / (q11EdgeS003G000082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082P01LogDown = N3.frac (2847561439) (277725468383) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt23 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2847561439 : Int) * 277725468383 = (2847561439 : Int) * 277725468383 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082P01LogDown = q11EdgeS003G000082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082P01LogH0 : Rat := ((9459660215660848423549245393926858936194548832258503166801095564889248593610743434457175177968358782176591585567688812 : Rat) / 9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785)
def q11EdgeS003G000082P01LogH1 : Rat := ((40882273765214034834085660866486084264451736749751341679496588799600747994674226460016425244387 : Rat) / 122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065)
def q11EdgeS003G000082P01LogH2 : Rat := ((318024145835409342187472399440593340109887009184817318807909253768957792 : Rat) / 1590001324935839909289193788214149632289601104449261343596805133981824585)
def q11EdgeS003G000082P01LogH3 : Rat := ((589024742425295927061824062861331030142944574575 : Rat) / 4122836062055345496618954545681989486579605817653)
def q11EdgeS003G000082P01LogH4 : Rat := ((848518771129463976738068 : Rat) / 7636012143067116530834211)
def q11EdgeS003G000082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P01LogP1 : Rat := ((8108606148879750721 : Rat) / 77131435788556732634689)
def q11EdgeS003G000082P01LogP2 : Rat := ((65749493677650502114790026747100019841 : Rat) / 5949258386804250355871507280926391755526126721)
def q11EdgeS003G000082P01LogP3 : Rat := ((533136748720327156111571383432118212848025109582234055361 : Rat) / 458874841251324649145510472789076372955151833895890719652757614424769)
def q11EdgeS003G000082P01LogP4 : Rat := ((4322995918867403349695947136583573562379642445527158326456251378422593665281 : Rat) / 35393675352960711344870916693942234106469938011225498585282672929814836698115980036550211841)
def q11EdgeS003G000082P01LogP5 : Rat := ((35053471289310294774644006482677384927909114562103300024047271742891958061527891367308992417601 : Rat) / 2729964997807912156914295172971236276522078672505245811649179409600100972170474727581726952540130691664681015152449)
def q11EdgeS003G000082P01LogP6 : Rat := ((284234792836081259529694196897505296148470486524229722944560232969675311091355348944168746925044613920116012840321 : Rat) / 210566119933428397895217887397958432373554634445264319427397405099354968794154860154063663623940478321122640368708644827337394062760703361)
theorem q11EdgeS003G000082P01LogH6_exact : hsum (q11EdgeS003G000082P01LogY ^ 2) 6 0 = q11EdgeS003G000082P01LogH6 := by
  have hBridge1 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt2 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge6 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge8 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082P01LogH5_exact : hsum (q11EdgeS003G000082P01LogY ^ 2) 5 1 = q11EdgeS003G000082P01LogH5 := by
  have hBridge1 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt2 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge6 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge8 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8108606148879750721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77131435788556732634689 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH6)) = q11EdgeS003G000082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P01LogY ^ 2) 5 0 q11EdgeS003G000082P01LogH6 q11EdgeS003G000082P01LogH5 q11EdgeS003G000082P01LogH6_exact hBridge32
theorem q11EdgeS003G000082P01LogH4_exact : hsum (q11EdgeS003G000082P01LogY ^ 2) 4 2 = q11EdgeS003G000082P01LogH4 := by
  have hBridge1 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt2 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge6 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge8 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P01LogH4 = N3.frac (848518771129463976738068) (7636012143067116530834211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (848445793674124058981579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8108606148879750721 : Int) * (1 : Int) * (848445793674124058981579 : Int) = (8108606148879750721 : Int) * 77131435788556732634689 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH5) = N3.frac (8108606148879750721) (848445793674124058981579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (848445793674124058981579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7636012143067116530834211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 848445793674124058981579 + (8108606148879750721 : Int) * 9) * (7636012143067116530834211 : Int) = (848518771129463976738068 : Int) * 9 * 848445793674124058981579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH5)) = N3.frac (848518771129463976738068) (7636012143067116530834211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7636012143067116530834211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7636012143067116530834211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (848518771129463976738068 : Int) * 7636012143067116530834211 = (848518771129463976738068 : Int) * 7636012143067116530834211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH5)) = q11EdgeS003G000082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P01LogY ^ 2) 4 1 q11EdgeS003G000082P01LogH5 q11EdgeS003G000082P01LogH4 q11EdgeS003G000082P01LogH5_exact hBridge32
theorem q11EdgeS003G000082P01LogH3_exact : hsum (q11EdgeS003G000082P01LogY ^ 2) 3 3 = q11EdgeS003G000082P01LogH3 := by
  have hBridge1 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt2 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge6 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge8 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P01LogH3 = N3.frac (589024742425295927061824062861331030142944574575) (4122836062055345496618954545681989486579605817653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P01LogH4 = N3.frac (848518771129463976738068) (7636012143067116530834211) := rfl
  have hInt19 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7636012143067116530834211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (588976580293620785231279220811712783797086545379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8108606148879750721 : Int) * (848518771129463976738068 : Int) * (588976580293620785231279220811712783797086545379 : Int) = (6880304525020261506406007088320906551147028 : Int) * 77131435788556732634689 * 7636012143067116530834211 := rfl
  have hBridge23 : ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH4) = N3.frac (6880304525020261506406007088320906551147028) (588976580293620785231279220811712783797086545379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (588976580293620785231279220811712783797086545379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4122836062055345496618954545681989486579605817653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 588976580293620785231279220811712783797086545379 + (6880304525020261506406007088320906551147028 : Int) * 7) * (4122836062055345496618954545681989486579605817653 : Int) = (589024742425295927061824062861331030142944574575 : Int) * 7 * 588976580293620785231279220811712783797086545379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH4)) = N3.frac (589024742425295927061824062861331030142944574575) (4122836062055345496618954545681989486579605817653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4122836062055345496618954545681989486579605817653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4122836062055345496618954545681989486579605817653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (589024742425295927061824062861331030142944574575 : Int) * 4122836062055345496618954545681989486579605817653 = (589024742425295927061824062861331030142944574575 : Int) * 4122836062055345496618954545681989486579605817653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH4)) = q11EdgeS003G000082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P01LogY ^ 2) 3 2 q11EdgeS003G000082P01LogH4 q11EdgeS003G000082P01LogH3 q11EdgeS003G000082P01LogH4_exact hBridge32
theorem q11EdgeS003G000082P01LogH2_exact : hsum (q11EdgeS003G000082P01LogY ^ 2) 2 4 = q11EdgeS003G000082P01LogH2 := by
  have hBridge1 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt2 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge6 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge8 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P01LogH2 = N3.frac (318024145835409342187472399440593340109887009184817318807909253768957792) (1590001324935839909289193788214149632289601104449261343596805133981824585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P01LogH3 = N3.frac (589024742425295927061824062861331030142944574575) (4122836062055345496618954545681989486579605817653) := rfl
  have hInt19 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4122836062055345496618954545681989486579605817653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (318000264987167981857838757642829926457920220889852268719361026796364917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8108606148879750721 : Int) * (589024742425295927061824062861331030142944574575 : Int) * (318000264987167981857838757642829926457920220889852268719361026796364917 : Int) = (4776169648272065926728359552682730393357658993010017709645394518575 : Int) * 77131435788556732634689 * 4122836062055345496618954545681989486579605817653 := rfl
  have hBridge23 : ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH3) = N3.frac (4776169648272065926728359552682730393357658993010017709645394518575) (318000264987167981857838757642829926457920220889852268719361026796364917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (318000264987167981857838757642829926457920220889852268719361026796364917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1590001324935839909289193788214149632289601104449261343596805133981824585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 318000264987167981857838757642829926457920220889852268719361026796364917 + (4776169648272065926728359552682730393357658993010017709645394518575 : Int) * 5) * (1590001324935839909289193788214149632289601104449261343596805133981824585 : Int) = (318024145835409342187472399440593340109887009184817318807909253768957792 : Int) * 5 * 318000264987167981857838757642829926457920220889852268719361026796364917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH3)) = N3.frac (318024145835409342187472399440593340109887009184817318807909253768957792) (1590001324935839909289193788214149632289601104449261343596805133981824585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1590001324935839909289193788214149632289601104449261343596805133981824585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1590001324935839909289193788214149632289601104449261343596805133981824585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (318024145835409342187472399440593340109887009184817318807909253768957792 : Int) * 1590001324935839909289193788214149632289601104449261343596805133981824585 = (318024145835409342187472399440593340109887009184817318807909253768957792 : Int) * 1590001324935839909289193788214149632289601104449261343596805133981824585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH3)) = q11EdgeS003G000082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P01LogY ^ 2) 2 3 q11EdgeS003G000082P01LogH3 q11EdgeS003G000082P01LogH2 q11EdgeS003G000082P01LogH3_exact hBridge32
theorem q11EdgeS003G000082P01LogH1_exact : hsum (q11EdgeS003G000082P01LogY ^ 2) 1 5 = q11EdgeS003G000082P01LogH1 := by
  have hBridge1 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt2 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge6 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge8 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P01LogH1 = N3.frac (40882273765214034834085660866486084264451736749751341679496588799600747994674226460016425244387) (122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P01LogH2 = N3.frac (318024145835409342187472399440593340109887009184817318807909253768957792) (1590001324935839909289193788214149632289601104449261343596805133981824585) := rfl
  have hInt19 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1590001324935839909289193788214149632289601104449261343596805133981824585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8108606148879750721 : Int) * (318024145835409342187472399440593340109887009184817318807909253768957792 : Int) * (122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065 : Int) = (2578732544413230759752084982803871478958346785890813495101565664611608350269517800930568032 : Int) * 77131435788556732634689 * 1590001324935839909289193788214149632289601104449261343596805133981824585 := rfl
  have hBridge23 : ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH2) = N3.frac (2578732544413230759752084982803871478958346785890813495101565664611608350269517800930568032) (122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065 + (2578732544413230759752084982803871478958346785890813495101565664611608350269517800930568032 : Int) * 3) * (122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065 : Int) = (40882273765214034834085660866486084264451736749751341679496588799600747994674226460016425244387 : Int) * 3 * 122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH2)) = N3.frac (40882273765214034834085660866486084264451736749751341679496588799600747994674226460016425244387) (122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40882273765214034834085660866486084264451736749751341679496588799600747994674226460016425244387 : Int) * 122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065 = (40882273765214034834085660866486084264451736749751341679496588799600747994674226460016425244387 : Int) * 122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH2)) = q11EdgeS003G000082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P01LogY ^ 2) 1 4 q11EdgeS003G000082P01LogH2 q11EdgeS003G000082P01LogH1 q11EdgeS003G000082P01LogH2_exact hBridge32
theorem q11EdgeS003G000082P01LogH0_exact : hsum (q11EdgeS003G000082P01LogY ^ 2) 0 6 = q11EdgeS003G000082P01LogH0 := by
  have hBridge1 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt2 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge6 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge8 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P01LogH0 = N3.frac (9459660215660848423549245393926858936194548832258503166801095564889248593610743434457175177968358782176591585567688812) (9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P01LogH1 = N3.frac (40882273765214034834085660866486084264451736749751341679496588799600747994674226460016425244387) (122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065) := rfl
  have hInt19 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8108606148879750721 : Int) * (40882273765214034834085660866486084264451736749751341679496588799600747994674226460016425244387 : Int) * (9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785 : Int) = (331498256432799841212619581525238045546232027826429436688910624898725040048503386491287416805935558471868064453027 : Int) * 77131435788556732634689 * 122639085098008864809977726344509841178918335208896352598004461701808409158971870826646484029065 := rfl
  have hBridge23 : ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH1) = N3.frac (331498256432799841212619581525238045546232027826429436688910624898725040048503386491287416805935558471868064453027) (9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785 + (331498256432799841212619581525238045546232027826429436688910624898725040048503386491287416805935558471868064453027 : Int) * 1) * (9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785 : Int) = (9459660215660848423549245393926858936194548832258503166801095564889248593610743434457175177968358782176591585567688812 : Int) * 1 * 9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH1)) = N3.frac (9459660215660848423549245393926858936194548832258503166801095564889248593610743434457175177968358782176591585567688812) (9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9459660215660848423549245393926858936194548832258503166801095564889248593610743434457175177968358782176591585567688812 : Int) * 9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785 = (9459660215660848423549245393926858936194548832258503166801095564889248593610743434457175177968358782176591585567688812 : Int) * 9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P01LogY ^ 2) * q11EdgeS003G000082P01LogH1)) = q11EdgeS003G000082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P01LogY ^ 2) 0 5 q11EdgeS003G000082P01LogH1 q11EdgeS003G000082P01LogH0 q11EdgeS003G000082P01LogH1_exact hBridge32
theorem q11EdgeS003G000082P01LogP0_exact : (q11EdgeS003G000082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P01LogP0 := by
  have hBridge1 : q11EdgeS003G000082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082P01LogP1_exact : (q11EdgeS003G000082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P01LogP1 := by
  have hBridge1 : q11EdgeS003G000082P01LogP1 = N3.frac (8108606148879750721) (77131435788556732634689) := rfl
  have hBridge2 : q11EdgeS003G000082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt4 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge8 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge10 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8108606148879750721 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 1 * 77131435788556732634689 := rfl
  have hBridge15 : (q11EdgeS003G000082P01LogP0 * (q11EdgeS003G000082P01LogY ^ 2)) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8108606148879750721 : Int) * 77131435788556732634689 = (8108606148879750721 : Int) * 77131435788556732634689 := rfl
  have hBridge19 : (q11EdgeS003G000082P01LogP0 * (q11EdgeS003G000082P01LogY ^ 2)) = q11EdgeS003G000082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P01LogY ^ 2) 0 q11EdgeS003G000082P01LogP0 q11EdgeS003G000082P01LogP1 q11EdgeS003G000082P01LogP0_exact hBridge19
theorem q11EdgeS003G000082P01LogP2_exact : (q11EdgeS003G000082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P01LogP2 := by
  have hBridge1 : q11EdgeS003G000082P01LogP2 = N3.frac (65749493677650502114790026747100019841) (5949258386804250355871507280926391755526126721) := rfl
  have hBridge2 : q11EdgeS003G000082P01LogP1 = N3.frac (8108606148879750721) (77131435788556732634689) := rfl
  have hBridge3 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt4 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge8 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge10 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge9.trans hBridge8
  have hInt11 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5949258386804250355871507280926391755526126721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8108606148879750721 : Int) * (8108606148879750721 : Int) * (5949258386804250355871507280926391755526126721 : Int) = (65749493677650502114790026747100019841 : Int) * 77131435788556732634689 * 77131435788556732634689 := rfl
  have hBridge15 : (q11EdgeS003G000082P01LogP1 * (q11EdgeS003G000082P01LogY ^ 2)) = N3.frac (65749493677650502114790026747100019841) (5949258386804250355871507280926391755526126721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5949258386804250355871507280926391755526126721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5949258386804250355871507280926391755526126721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65749493677650502114790026747100019841 : Int) * 5949258386804250355871507280926391755526126721 = (65749493677650502114790026747100019841 : Int) * 5949258386804250355871507280926391755526126721 := rfl
  have hBridge19 : (q11EdgeS003G000082P01LogP1 * (q11EdgeS003G000082P01LogY ^ 2)) = q11EdgeS003G000082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P01LogY ^ 2) 1 q11EdgeS003G000082P01LogP1 q11EdgeS003G000082P01LogP2 q11EdgeS003G000082P01LogP1_exact hBridge19
theorem q11EdgeS003G000082P01LogP3_exact : (q11EdgeS003G000082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P01LogP3 := by
  have hBridge1 : q11EdgeS003G000082P01LogP3 = N3.frac (533136748720327156111571383432118212848025109582234055361) (458874841251324649145510472789076372955151833895890719652757614424769) := rfl
  have hBridge2 : q11EdgeS003G000082P01LogP2 = N3.frac (65749493677650502114790026747100019841) (5949258386804250355871507280926391755526126721) := rfl
  have hBridge3 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt4 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge8 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge10 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge9.trans hBridge8
  have hInt11 : (5949258386804250355871507280926391755526126721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (458874841251324649145510472789076372955151833895890719652757614424769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65749493677650502114790026747100019841 : Int) * (8108606148879750721 : Int) * (458874841251324649145510472789076372955151833895890719652757614424769 : Int) = (533136748720327156111571383432118212848025109582234055361 : Int) * 5949258386804250355871507280926391755526126721 * 77131435788556732634689 := rfl
  have hBridge15 : (q11EdgeS003G000082P01LogP2 * (q11EdgeS003G000082P01LogY ^ 2)) = N3.frac (533136748720327156111571383432118212848025109582234055361) (458874841251324649145510472789076372955151833895890719652757614424769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (458874841251324649145510472789076372955151833895890719652757614424769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458874841251324649145510472789076372955151833895890719652757614424769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (533136748720327156111571383432118212848025109582234055361 : Int) * 458874841251324649145510472789076372955151833895890719652757614424769 = (533136748720327156111571383432118212848025109582234055361 : Int) * 458874841251324649145510472789076372955151833895890719652757614424769 := rfl
  have hBridge19 : (q11EdgeS003G000082P01LogP2 * (q11EdgeS003G000082P01LogY ^ 2)) = q11EdgeS003G000082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P01LogY ^ 2) 2 q11EdgeS003G000082P01LogP2 q11EdgeS003G000082P01LogP3 q11EdgeS003G000082P01LogP2_exact hBridge19
theorem q11EdgeS003G000082P01LogP4_exact : (q11EdgeS003G000082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P01LogP4 := by
  have hBridge1 : q11EdgeS003G000082P01LogP4 = N3.frac (4322995918867403349695947136583573562379642445527158326456251378422593665281) (35393675352960711344870916693942234106469938011225498585282672929814836698115980036550211841) := rfl
  have hBridge2 : q11EdgeS003G000082P01LogP3 = N3.frac (533136748720327156111571383432118212848025109582234055361) (458874841251324649145510472789076372955151833895890719652757614424769) := rfl
  have hBridge3 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt4 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge8 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge10 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge9.trans hBridge8
  have hInt11 : (458874841251324649145510472789076372955151833895890719652757614424769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35393675352960711344870916693942234106469938011225498585282672929814836698115980036550211841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (533136748720327156111571383432118212848025109582234055361 : Int) * (8108606148879750721 : Int) * (35393675352960711344870916693942234106469938011225498585282672929814836698115980036550211841 : Int) = (4322995918867403349695947136583573562379642445527158326456251378422593665281 : Int) * 458874841251324649145510472789076372955151833895890719652757614424769 * 77131435788556732634689 := rfl
  have hBridge15 : (q11EdgeS003G000082P01LogP3 * (q11EdgeS003G000082P01LogY ^ 2)) = N3.frac (4322995918867403349695947136583573562379642445527158326456251378422593665281) (35393675352960711344870916693942234106469938011225498585282672929814836698115980036550211841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35393675352960711344870916693942234106469938011225498585282672929814836698115980036550211841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35393675352960711344870916693942234106469938011225498585282672929814836698115980036550211841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4322995918867403349695947136583573562379642445527158326456251378422593665281 : Int) * 35393675352960711344870916693942234106469938011225498585282672929814836698115980036550211841 = (4322995918867403349695947136583573562379642445527158326456251378422593665281 : Int) * 35393675352960711344870916693942234106469938011225498585282672929814836698115980036550211841 := rfl
  have hBridge19 : (q11EdgeS003G000082P01LogP3 * (q11EdgeS003G000082P01LogY ^ 2)) = q11EdgeS003G000082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P01LogY ^ 2) 3 q11EdgeS003G000082P01LogP3 q11EdgeS003G000082P01LogP4 q11EdgeS003G000082P01LogP3_exact hBridge19
theorem q11EdgeS003G000082P01LogP5_exact : (q11EdgeS003G000082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P01LogP5 := by
  have hBridge1 : q11EdgeS003G000082P01LogP5 = N3.frac (35053471289310294774644006482677384927909114562103300024047271742891958061527891367308992417601) (2729964997807912156914295172971236276522078672505245811649179409600100972170474727581726952540130691664681015152449) := rfl
  have hBridge2 : q11EdgeS003G000082P01LogP4 = N3.frac (4322995918867403349695947136583573562379642445527158326456251378422593665281) (35393675352960711344870916693942234106469938011225498585282672929814836698115980036550211841) := rfl
  have hBridge3 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt4 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge8 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge10 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge9.trans hBridge8
  have hInt11 : (35393675352960711344870916693942234106469938011225498585282672929814836698115980036550211841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2729964997807912156914295172971236276522078672505245811649179409600100972170474727581726952540130691664681015152449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4322995918867403349695947136583573562379642445527158326456251378422593665281 : Int) * (8108606148879750721 : Int) * (2729964997807912156914295172971236276522078672505245811649179409600100972170474727581726952540130691664681015152449 : Int) = (35053471289310294774644006482677384927909114562103300024047271742891958061527891367308992417601 : Int) * 35393675352960711344870916693942234106469938011225498585282672929814836698115980036550211841 * 77131435788556732634689 := rfl
  have hBridge15 : (q11EdgeS003G000082P01LogP4 * (q11EdgeS003G000082P01LogY ^ 2)) = N3.frac (35053471289310294774644006482677384927909114562103300024047271742891958061527891367308992417601) (2729964997807912156914295172971236276522078672505245811649179409600100972170474727581726952540130691664681015152449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2729964997807912156914295172971236276522078672505245811649179409600100972170474727581726952540130691664681015152449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2729964997807912156914295172971236276522078672505245811649179409600100972170474727581726952540130691664681015152449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35053471289310294774644006482677384927909114562103300024047271742891958061527891367308992417601 : Int) * 2729964997807912156914295172971236276522078672505245811649179409600100972170474727581726952540130691664681015152449 = (35053471289310294774644006482677384927909114562103300024047271742891958061527891367308992417601 : Int) * 2729964997807912156914295172971236276522078672505245811649179409600100972170474727581726952540130691664681015152449 := rfl
  have hBridge19 : (q11EdgeS003G000082P01LogP4 * (q11EdgeS003G000082P01LogY ^ 2)) = q11EdgeS003G000082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P01LogY ^ 2) 4 q11EdgeS003G000082P01LogP4 q11EdgeS003G000082P01LogP5 q11EdgeS003G000082P01LogP4_exact hBridge19
theorem q11EdgeS003G000082P01LogP6_exact : (q11EdgeS003G000082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P01LogP6 := by
  have hBridge1 : q11EdgeS003G000082P01LogP6 = N3.frac (284234792836081259529694196897505296148470486524229722944560232969675311091355348944168746925044613920116012840321) (210566119933428397895217887397958432373554634445264319427397405099354968794154860154063663623940478321122640368708644827337394062760703361) := rfl
  have hBridge2 : q11EdgeS003G000082P01LogP5 = N3.frac (35053471289310294774644006482677384927909114562103300024047271742891958061527891367308992417601) (2729964997807912156914295172971236276522078672505245811649179409600100972170474727581726952540130691664681015152449) := rfl
  have hBridge3 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hInt4 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge8 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge10 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge9.trans hBridge8
  have hInt11 : (2729964997807912156914295172971236276522078672505245811649179409600100972170474727581726952540130691664681015152449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210566119933428397895217887397958432373554634445264319427397405099354968794154860154063663623940478321122640368708644827337394062760703361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35053471289310294774644006482677384927909114562103300024047271742891958061527891367308992417601 : Int) * (8108606148879750721 : Int) * (210566119933428397895217887397958432373554634445264319427397405099354968794154860154063663623940478321122640368708644827337394062760703361 : Int) = (284234792836081259529694196897505296148470486524229722944560232969675311091355348944168746925044613920116012840321 : Int) * 2729964997807912156914295172971236276522078672505245811649179409600100972170474727581726952540130691664681015152449 * 77131435788556732634689 := rfl
  have hBridge15 : (q11EdgeS003G000082P01LogP5 * (q11EdgeS003G000082P01LogY ^ 2)) = N3.frac (284234792836081259529694196897505296148470486524229722944560232969675311091355348944168746925044613920116012840321) (210566119933428397895217887397958432373554634445264319427397405099354968794154860154063663623940478321122640368708644827337394062760703361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210566119933428397895217887397958432373554634445264319427397405099354968794154860154063663623940478321122640368708644827337394062760703361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210566119933428397895217887397958432373554634445264319427397405099354968794154860154063663623940478321122640368708644827337394062760703361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (284234792836081259529694196897505296148470486524229722944560232969675311091355348944168746925044613920116012840321 : Int) * 210566119933428397895217887397958432373554634445264319427397405099354968794154860154063663623940478321122640368708644827337394062760703361 = (284234792836081259529694196897505296148470486524229722944560232969675311091355348944168746925044613920116012840321 : Int) * 210566119933428397895217887397958432373554634445264319427397405099354968794154860154063663623940478321122640368708644827337394062760703361 := rfl
  have hBridge19 : (q11EdgeS003G000082P01LogP5 * (q11EdgeS003G000082P01LogY ^ 2)) = q11EdgeS003G000082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P01LogY ^ 2) 5 q11EdgeS003G000082P01LogP5 q11EdgeS003G000082P01LogP6 q11EdgeS003G000082P01LogP5_exact hBridge19
def q11EdgeS003G000082P01LogPositive : QI := ⟨((1546794479389 : Rat) / 1099511627776), ((1546794479391 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082P01LogPositive_exact : logPos q11EdgeS003G000082P01LogArgument q11EdgeS003G000082P01LogK = q11EdgeS003G000082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082P01LogArgument q11EdgeS003G000082P01LogK q11EdgeS003G000082P01LogDown q11EdgeS003G000082P01LogUp q11EdgeS003G000082P01LogY q11EdgeS003G000082P01LogH0 q11EdgeS003G000082P01LogP6 q11EdgeS003G000082P01LogPositive
    q11EdgeS003G000082P01LogDown_exact q11EdgeS003G000082P01LogUp_exact q11EdgeS003G000082P01LogY_exact q11EdgeS003G000082P01LogH0_exact q11EdgeS003G000082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P01LogDown = N3.frac (140286514911) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G000082P01LogUp = N3.frac (1122292119289) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G000082P01LogY = N3.frac (2847561439) (277725468383) := rfl
  have hBridge7 : q11EdgeS003G000082P01LogH0 = N3.frac (9459660215660848423549245393926858936194548832258503166801095564889248593610743434457175177968358782176591585567688812) (9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785) := rfl
  have hBridge8 : q11EdgeS003G000082P01LogP6 = N3.frac (284234792836081259529694196897505296148470486524229722944560232969675311091355348944168746925044613920116012840321) (210566119933428397895217887397958432373554634445264319427397405099354968794154860154063663623940478321122640368708644827337394062760703361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (140286514911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140286514910 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (277725468383 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277725468382 rfl
  have hInt15 : (0 : Int) * 277725468383 ≤ (2847561439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2847561439 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G000082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2847561439 : Int) * (9459660215660848423549245393926858936194548832258503166801095564889248593610743434457175177968358782176591585567688812 : Int) * (2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655 : Int) = (26936963656158255872922770701294488293100158656741792897642184713532546600850934780082675933650660830243062687514419585402920468 : Int) * 277725468383 * 9459328717404415623708032774345333698149002600230676737364406654264349868570694931070683890551552846618119717503235785 := rfl
  have hBridge21 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogH0) = N3.frac (26936963656158255872922770701294488293100158656741792897642184713532546600850934780082675933650660830243062687514419585402920468) (2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (26936963656158255872922770701294488293100158656741792897642184713532546600850934780082675933650660830243062687514419585402920468 : Int) * (2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655 : Int) = (53873927312316511745845541402588976586200317313483585795284369427065093201701869560165351867301321660486125375028839170805840936 : Int) * 1 * 2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogH0)) = N3.frac (53873927312316511745845541402588976586200317313483585795284369427065093201701869560165351867301321660486125375028839170805840936) (2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (210566119933428397895217887397958432373554634445264319427397405099354968794154860154063663623940478321122640368708644827337394062760703361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (58479574284102354584442679133437758748909891273951378489211670693897151359535007248923194520759828513846842778785272201533467928850859638980247335263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2847561439 : Int) * (284234792836081259529694196897505296148470486524229722944560232969675311091355348944168746925044613920116012840321 : Int) * (58479574284102354584442679133437758748909891273951378489211670693897151359535007248923194520759828513846842778785272201533467928850859638980247335263 : Int) = (809376035702178442507308470547409516610659776255965698234583254217303872214072497899804287652706865953564984570526943981919 : Int) * 277725468383 * 210566119933428397895217887397958432373554634445264319427397405099354968794154860154063663623940478321122640368708644827337394062760703361 := rfl
  have hBridge31 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogP6) = N3.frac (809376035702178442507308470547409516610659776255965698234583254217303872214072497899804287652706865953564984570526943981919) (58479574284102354584442679133437758748909891273951378489211670693897151359535007248923194520759828513846842778785272201533467928850859638980247335263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (277725468383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2847561439 : Int) * (2847561439 : Int) * (77131435788556732634689 : Int) = (8108606148879750721 : Int) * 277725468383 * 277725468383 := rfl
  have hBridge36 : (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) = N3.frac (8108606148879750721) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G000082P01LogY ^ 2) = (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogY) := pow_two q11EdgeS003G000082P01LogY
  have hBridge38 : (q11EdgeS003G000082P01LogY ^ 2) = N3.frac (8108606148879750721) (77131435788556732634689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77131435788556732634689 - (8108606148879750721 : Int) * 1) * (77131435788556732634689 : Int) = (77123327182407852883968 : Int) * 1 * 77131435788556732634689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G000082P01LogY ^ 2)) = N3.frac (77123327182407852883968) (77131435788556732634689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (58479574284102354584442679133437758748909891273951378489211670693897151359535007248923194520759828513846842778785272201533467928850859638980247335263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77131435788556732634689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (58473426494543194150684540272376454617810889522065347798325840991921792990281935854577701629000521434894187390228134969166726786005322961658950189056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77123327182407852883968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (809376035702178442507308470547409516610659776255965698234583254217303872214072497899804287652706865953564984570526943981919 : Int) * 77131435788556732634689 * (58473426494543194150684540272376454617810889522065347798325840991921792990281935854577701629000521434894187390228134969166726786005322961658950189056 : Int) = (809376035702178442507308470547409516610659776255965698234583254217303872214072497899804287652706865953564984570526943981919 : Int) * 58479574284102354584442679133437758748909891273951378489211670693897151359535007248923194520759828513846842778785272201533467928850859638980247335263 * (77123327182407852883968 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogP6) / ((1 : Rat) - (q11EdgeS003G000082P01LogY ^ 2))) = N3.frac (809376035702178442507308470547409516610659776255965698234583254217303872214072497899804287652706865953564984570526943981919) (58473426494543194150684540272376454617810889522065347798325840991921792990281935854577701629000521434894187390228134969166726786005322961658950189056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58473426494543194150684540272376454617810889522065347798325840991921792990281935854577701629000521434894187390228134969166726786005322961658950189056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (29236713247271597075342270136188227308905444761032673899162920495960896495140967927288850814500260717447093695114067484583363393002661480829475094528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (809376035702178442507308470547409516610659776255965698234583254217303872214072497899804287652706865953564984570526943981919 : Int) * (29236713247271597075342270136188227308905444761032673899162920495960896495140967927288850814500260717447093695114067484583363393002661480829475094528 : Int) = (809376035702178442507308470547409516610659776255965698234583254217303872214072497899804287652706865953564984570526943981919 : Int) * 1 * 58473426494543194150684540272376454617810889522065347798325840991921792990281935854577701629000521434894187390228134969166726786005322961658950189056 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogP6) / ((1 : Rat) - (q11EdgeS003G000082P01LogY ^ 2)))) = N3.frac (809376035702178442507308470547409516610659776255965698234583254217303872214072497899804287652706865953564984570526943981919) (29236713247271597075342270136188227308905444761032673899162920495960896495140967927288850814500260717447093695114067484583363393002661480829475094528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G000082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G000082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G000082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G000082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1122292119289 : Int) * 137438953472 - (140286514911 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G000082P01LogUp - q11EdgeS003G000082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1122292119288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (140286514911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1122292119288 : Int) = (1 : Int) * 1099511627776 * (140286514911 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G000082P01LogUp - q11EdgeS003G000082P01LogDown) / q11EdgeS003G000082P01LogDown) = N3.frac (1) (1122292119288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (29236713247271597075342270136188227308905444761032673899162920495960896495140967927288850814500260717447093695114067484583363393002661480829475094528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((53873927312316511745845541402588976586200317313483585795284369427065093201701869560165351867301321660486125375028839170805840936 : Int) * 29236713247271597075342270136188227308905444761032673899162920495960896495140967927288850814500260717447093695114067484583363393002661480829475094528 - (809376035702178442507308470547409516610659776255965698234583254217303872214072497899804287652706865953564984570526943981919 : Int) * 2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655) * (33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840 : Int) = (692489420451507478390132800369039709621863030759120063449265831096847717348231544290690659732008470788385476817099245930031822087569742762767546302563 : Int) * 2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655 * 29236713247271597075342270136188227308905444761032673899162920495960896495140967927288850814500260717447093695114067484583363393002661480829475094528 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogP6) / ((1 : Rat) - (q11EdgeS003G000082P01LogY ^ 2))))) = N3.frac (692489420451507478390132800369039709621863030759120063449265831096847717348231544290690659732008470788385476817099245930031822087569742762767546302563) (33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G000082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3220405941066617452814132881860485319307879323863290629723851506503566308201581760026800412249355423798693963800120157689455482379729653392605184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((692489420451507478390132800369039709621863030759120063449265831096847717348231544290690659732008470788385476817099245930031822087569742762767546302563 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840) * (3220405941066617452814132881860485319307879323863290629723851506503566308201581760026800412249355423798693963800120157689455482379729653392605184000000000000000000000 : Int) = (4530471534084411724619684854928611167147198050377443539952252519675407113142209629222225745696577235966620971018250714130638269417167780007118206599874128444928857331 : Int) * 33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogP6) / ((1 : Rat) - (q11EdgeS003G000082P01LogY ^ 2))))) + ((q11EdgeS003G000082P01LogK : Rat) * L2.lo)) = N3.frac (4530471534084411724619684854928611167147198050377443539952252519675407113142209629222225745696577235966620971018250714130638269417167780007118206599874128444928857331) (3220405941066617452814132881860485319307879323863290629723851506503566308201581760026800412249355423798693963800120157689455482379729653392605184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (29236713247271597075342270136188227308905444761032673899162920495960896495140967927288850814500260717447093695114067484583363393002661480829475094528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((53873927312316511745845541402588976586200317313483585795284369427065093201701869560165351867301321660486125375028839170805840936 : Int) * 29236713247271597075342270136188227308905444761032673899162920495960896495140967927288850814500260717447093695114067484583363393002661480829475094528 + (809376035702178442507308470547409516610659776255965698234583254217303872214072497899804287652706865953564984570526943981919 : Int) * 2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655) * (33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840 : Int) = (692489420451507478390134670027682181654065222641687027965249201720930868628994466178007901703953285295855625365003723682892174822684100680008144535453 : Int) * 2627096498629903973126716481494572747508865287273349600729592115008448511547780740479409583183562722534994256078353801707211685655 * 29236713247271597075342270136188227308905444761032673899162920495960896495140967927288850814500260717447093695114067484583363393002661480829475094528 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogP6) / ((1 : Rat) - (q11EdgeS003G000082P01LogY ^ 2))))) = N3.frac (692489420451507478390134670027682181654065222641687027965249201720930868628994466178007901703953285295855625365003723682892174822684100680008144535453) (33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1122292119288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((692489420451507478390134670027682181654065222641687027965249201720930868628994466178007901703953285295855625365003723682892174822684100680008144535453 : Int) * 1122292119288 + (1 : Int) * 33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840) * (33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840 : Int) = (692489420481596261176938793686881408725754233713802872975672352514286217624676485166801492695253892018955341253143783803970518267616749099307497439133 : Int) * 33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840 * 1122292119288 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogP6) / ((1 : Rat) - (q11EdgeS003G000082P01LogY ^ 2))))) + ((q11EdgeS003G000082P01LogUp - q11EdgeS003G000082P01LogDown) / q11EdgeS003G000082P01LogDown)) = N3.frac (692489420481596261176938793686881408725754233713802872975672352514286217624676485166801492695253892018955341253143783803970518267616749099307497439133) (33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G000082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3220405941066617452814132881860485319307879323863290629723851506503566308201581760026800412249355423798693963800120157689455482379729653392605184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((692489420481596261176938793686881408725754233713802872975672352514286217624676485166801492695253892018955341253143783803970518267616749099307497439133 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840) * (3220405941066617452814132881860485319307879323863290629723851506503566308201581760026800412249355423798693963800120157689455482379729653392605184000000000000000000000 : Int) = (4530471534087281214561696001561667720830281760758882521448107669785215460556561215299131997972713735099025976455867075761196424726440594016396267567739705000249223949 : Int) * 33768403800598694622020322007297402541785788698992738353533173172834835451887817956018622690747801128651393217856747944693784718918074010358043734179840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogP6) / ((1 : Rat) - (q11EdgeS003G000082P01LogY ^ 2))))) + ((q11EdgeS003G000082P01LogUp - q11EdgeS003G000082P01LogDown) / q11EdgeS003G000082P01LogDown)) + ((q11EdgeS003G000082P01LogK : Rat) * L2.hi)) = N3.frac (4530471534087281214561696001561667720830281760758882521448107669785215460556561215299131997972713735099025976455867075761196424726440594016396267567739705000249223949) (3220405941066617452814132881860485319307879323863290629723851506503566308201581760026800412249355423798693963800120157689455482379729653392605184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3220405941066617452814132881860485319307879323863290629723851506503566308201581760026800412249355423798693963800120157689455482379729653392605184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1546794479389 : Int) * 3220405941066617452814132881860485319307879323863290629723851506503566308201581760026800412249355423798693963800120157689455482379729653392605184000000000000000000000 ≤ (4530471534084411724619684854928611167147198050377443539952252519675407113142209629222225745696577235966620971018250714130638269417167780007118206599874128444928857331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 602242831111205395836049455278314007200643994329997387977146759973532232577772135926762503841986172350891528946650318263992569346654997770916707193031496523480825856 rfl
  have hInt114 : (4530471534084411724619684854928611167147198050377443539952252519675407113142209629222225745696577235966620971018250714130638269417167780007118206599874128444928857331 : Int) * 1099511627776 < ((1546794479389 : Int)+1) * 3220405941066617452814132881860485319307879323863290629723851506503566308201581760026800412249355423798693963800120157689455482379729653392605184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2618163109955412056978083426582171312107235329533293241746704746530034075623809624100037908407369251447802434853469839425462913033074655621688476806968503476519174143 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogP6) / ((1 : Rat) - (q11EdgeS003G000082P01LogY ^ 2))))) + ((q11EdgeS003G000082P01LogK : Rat) * L2.lo))) = N3.frac (1546794479389) 1099511627776 := root129_rdn_cert (1546794479389 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3220405941066617452814132881860485319307879323863290629723851506503566308201581760026800412249355423798693963800120157689455482379729653392605184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1546794479391 : Int)-1) * 3220405941066617452814132881860485319307879323863290629723851506503566308201581760026800412249355423798693963800120157689455482379729653392605184000000000000000000000 < (4530471534087281214561696001561667720830281760758882521448107669785215460556561215299131997972713735099025976455867075761196424726440594016396267567739705000249223949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536874447072123624670149683769927124658489072193946252601496462416199075362761738186509293029270026955894562972197048104905525172342925761161629890070709845752807423 rfl
  have hInt118 : (4530471534087281214561696001561667720830281760758882521448107669785215460556561215299131997972713735099025976455867075761196424726440594016396267567739705000249223949 : Int) * 1099511627776 ≤ (1546794479391 : Int) * 3220405941066617452814132881860485319307879323863290629723851506503566308201581760026800412249355423798693963800120157689455482379729653392605184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2683531493994493828143983198090558194649390251669344377122355044087367232838820021840291119220085396842799400827923109584549957207386727631443554109929290154247192576 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogP6) / ((1 : Rat) - (q11EdgeS003G000082P01LogY ^ 2))))) + ((q11EdgeS003G000082P01LogUp - q11EdgeS003G000082P01LogDown) / q11EdgeS003G000082P01LogDown)) + ((q11EdgeS003G000082P01LogK : Rat) * L2.hi))) = N3.frac (1546794479391) 1099511627776 := root129_rup_cert (1546794479391 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G000082P01LogPositive.lo = N3.frac (1546794479389) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G000082P01LogPositive.hi = N3.frac (1546794479391) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1546794479389 : Int) * 1099511627776 = (1546794479389 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogP6) / ((1 : Rat) - (q11EdgeS003G000082P01LogY ^ 2))))) + ((q11EdgeS003G000082P01LogK : Rat) * L2.lo))) = q11EdgeS003G000082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1546794479391 : Int) * 1099511627776 = (1546794479391 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P01LogY * q11EdgeS003G000082P01LogP6) / ((1 : Rat) - (q11EdgeS003G000082P01LogY ^ 2))))) + ((q11EdgeS003G000082P01LogUp - q11EdgeS003G000082P01LogDown) / q11EdgeS003G000082P01LogDown)) + ((q11EdgeS003G000082P01LogK : Rat) * L2.hi))) = q11EdgeS003G000082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G000082P01LogValue : QI := ⟨((1546794479389 : Rat) / 1099511627776), ((1546794479391 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082P01LogValue_exact : logI q11EdgeS003G000082P01LogArgument = q11EdgeS003G000082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082P01LogArgument q11EdgeS003G000082P01LogK q11EdgeS003G000082P01LogPositive q11EdgeS003G000082P01LogValue q11EdgeS003G000082P01LogK_exact q11EdgeS003G000082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P01LogArgument = N3.frac (25958289589122820134393827257289959613877569) (6357845865147617462201616072018840006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6357845865147617462201616072018840006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6357845865147617462201616072018840006249999 rfl
  have hInt7 : (0 : Int) * 6357845865147617462201616072018840006250000 < (25958289589122820134393827257289959613877569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25958289589122820134393827257289959613877568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P01LogPositive.lo = N3.frac (1546794479389) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G000082P01LogPositive.hi = N3.frac (1546794479391) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G000082P01LogValue.lo = N3.frac (1546794479389) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G000082P01LogValue.hi = N3.frac (1546794479391) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1546794479389 : Int) * 1099511627776 = (1546794479389 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G000082P01LogPositive.lo = q11EdgeS003G000082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1546794479391 : Int) * 1099511627776 = (1546794479391 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G000082P01LogPositive.hi = q11EdgeS003G000082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082P01AtanMagnitude : Rat := ((5067220320881262005087 : Rat) / 530629634275000000000)
def q11EdgeS003G000082P01AtanReduced : Rat := ((530629634275000000000 : Rat) / 5067220320881262005087)
def q11EdgeS003G000082P01AtanRatio : Rat := ((530629634275000000000 : Rat) / 5067220320881262005087)
def q11EdgeS003G000082P01AtanDown : Rat := ((115138757737 : Rat) / 1099511627776)
def q11EdgeS003G000082P01AtanUp : Rat := ((57569378869 : Rat) / 549755813888)
def q11EdgeS003G000082P01AtanIndex : Nat := 0
theorem q11EdgeS003G000082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082P01AtanArgument = q11EdgeS003G000082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082P01AtanArgument = N3.frac (5067220320881262005087) (530629634275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (530629634275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530629634274999999999 rfl
  have hInt5 : (0 : Int) * 530629634275000000000 ≤ (5067220320881262005087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5067220320881262005087 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082P01AtanMagnitude = N3.frac (5067220320881262005087) (530629634275000000000) := rfl
  have hInt8 : (530629634275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (530629634275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5067220320881262005087 : Int) * 530629634275000000000 = (5067220320881262005087 : Int) * 530629634275000000000 := rfl
  have hBridge11 : q11EdgeS003G000082P01AtanArgument = q11EdgeS003G000082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082P01AtanMagnitude = q11EdgeS003G000082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G000082P01AtanMagnitude = N3.frac (5067220320881262005087) (530629634275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (530629634275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530629634274999999999 rfl
  have hInt5 : (1 : Int) * 530629634275000000000 < (5067220320881262005087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4536590686606262005086 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (530629634275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5067220320881262005087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5067220320881262005087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 530629634275000000000 * (5067220320881262005087 : Int) = (530629634275000000000 : Int) * 1 * (5067220320881262005087 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082P01AtanMagnitude) = N3.frac (530629634275000000000) (5067220320881262005087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082P01AtanReduced = N3.frac (530629634275000000000) (5067220320881262005087) := rfl
  have hInt14 : (5067220320881262005087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5067220320881262005087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (530629634275000000000 : Int) * 5067220320881262005087 = (530629634275000000000 : Int) * 5067220320881262005087 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082P01AtanMagnitude) = q11EdgeS003G000082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082P01AtanIndex_exact : atIdx q11EdgeS003G000082P01AtanReduced = q11EdgeS003G000082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G000082P01AtanReduced = N3.frac (530629634275000000000) (5067220320881262005087) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5067220320881262005087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5067220320881262005086 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (530629634275000000000 : Int) * 8 < (1 : Int) * 5067220320881262005087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822183246681262005086 rfl
  have hBridge13 : q11EdgeS003G000082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G000082P01AtanIndex]
theorem q11EdgeS003G000082P01AtanRatio_exact : (q11EdgeS003G000082P01AtanReduced - (q11EdgeS003G000082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082P01AtanReduced * ((q11EdgeS003G000082P01AtanIndex : Rat) / 4)) = q11EdgeS003G000082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G000082P01AtanReduced = N3.frac (530629634275000000000) (5067220320881262005087) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G000082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G000082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G000082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5067220320881262005087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5067220320881262005087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((530629634275000000000 : Int) * 1 - (0 : Int) * 5067220320881262005087) * (5067220320881262005087 : Int) = (530629634275000000000 : Int) * 5067220320881262005087 * 1 := rfl
  have hBridge16 : (q11EdgeS003G000082P01AtanReduced - ((q11EdgeS003G000082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (530629634275000000000) (5067220320881262005087) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5067220320881262005087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (530629634275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5067220320881262005087 * 1 := rfl
  have hBridge22 : (q11EdgeS003G000082P01AtanReduced * ((q11EdgeS003G000082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082P01AtanReduced * ((q11EdgeS003G000082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5067220320881262005087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5067220320881262005087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (530629634275000000000 : Int) * 1 * (5067220320881262005087 : Int) = (530629634275000000000 : Int) * 5067220320881262005087 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082P01AtanReduced - ((q11EdgeS003G000082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P01AtanReduced * ((q11EdgeS003G000082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (530629634275000000000) (5067220320881262005087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082P01AtanRatio = N3.frac (530629634275000000000) (5067220320881262005087) := rfl
  have hInt35 : (5067220320881262005087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5067220320881262005087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (530629634275000000000 : Int) * 5067220320881262005087 = (530629634275000000000 : Int) * 5067220320881262005087 := rfl
  have hBridge38 : ((q11EdgeS003G000082P01AtanReduced - ((q11EdgeS003G000082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P01AtanReduced * ((q11EdgeS003G000082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082P01AtanDown_exact : rdn q11EdgeS003G000082P01AtanRatio = q11EdgeS003G000082P01AtanDown := by
  have hBridge1 : q11EdgeS003G000082P01AtanRatio = N3.frac (530629634275000000000) (5067220320881262005087) := rfl
  have hInt2 : 0 < (5067220320881262005087 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (115138757737 : Int) * 5067220320881262005087 ≤ (530629634275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1937783275865045391881 rfl
  have hInt4 : (530629634275000000000 : Int) * 1099511627776 < ((115138757737 : Int)+1) * 5067220320881262005087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3129437045016216613205 rfl
  have hBridge5 : (rdn q11EdgeS003G000082P01AtanRatio) = N3.frac (115138757737) 1099511627776 := root129_rdn_cert (115138757737 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115138757737 : Int) * 1099511627776 = (115138757737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082P01AtanRatio) = q11EdgeS003G000082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082P01AtanUp_exact : rup q11EdgeS003G000082P01AtanRatio = q11EdgeS003G000082P01AtanUp := by
  have hBridge1 : q11EdgeS003G000082P01AtanRatio = N3.frac (530629634275000000000) (5067220320881262005087) := rfl
  have hInt2 : 0 < (5067220320881262005087 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((115138757738 : Int)-1) * 5067220320881262005087 < (530629634275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1937783275865045391880 rfl
  have hInt4 : (530629634275000000000 : Int) * 1099511627776 ≤ (115138757738 : Int) * 5067220320881262005087 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3129437045016216613206 rfl
  have hBridge5 : (rup q11EdgeS003G000082P01AtanRatio) = N3.frac (115138757738) 1099511627776 := root129_rup_cert (115138757738 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P01AtanUp = N3.frac (57569378869) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115138757738 : Int) * 549755813888 = (57569378869 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082P01AtanRatio) = q11EdgeS003G000082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082P01AtanH0 : Rat := ((8915003627370233189752329671342083182919695366867833715439560669915747406353484626091448112191651531602444142955367809001813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G000082P01AtanH1 : Rat := ((2450958973241078126008320391129435330322939616421505037134234032122851367702071348819895571688601083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G000082P01AtanH2 : Rat := ((1214915440830569277878616843536129802091601643377914343272385378482364121013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G000082P01AtanH3 : Rat := ((143465682120555494877076316713929062716910341947679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G000082P01AtanH4 : Rat := ((13178871613961944725517415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G000082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P01AtanP1 : Rat := ((13256933533219577361169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G000082P01AtanP2 : Rat := ((175746286704201707053786150577691941469046561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G000082P01AtanP3 : Rat := ((2329856841547753568106939375103967157099164717485599658158774389809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G000082P01AtanP4 : Rat := ((30886757290315465715025880621998673433060986712904395006377950612136617706934478385926721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G000082P01AtanP5 : Rat := ((409463688454397346246913261581883785935781306671419835407792520797134695376340419889261295462000548783784896849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G000082P01AtanP6 : Rat := ((5428232902106874076972258216690369406970834057298708363354094500871502226188436756040239709164733240894432880912027477503220283056481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G000082P01AtanH6_exact : hsum (-q11EdgeS003G000082P01AtanDown ^ 2) 6 0 = q11EdgeS003G000082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115138757737 : Int) * (115138757737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01AtanDown ^ 2) = (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) := pow_two q11EdgeS003G000082P01AtanDown
  have hBridge8 : (q11EdgeS003G000082P01AtanDown ^ 2) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P01AtanDown ^ 2)) = N3.frac (-13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082P01AtanH5_exact : hsum (-q11EdgeS003G000082P01AtanDown ^ 2) 5 1 = q11EdgeS003G000082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115138757737 : Int) * (115138757737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01AtanDown ^ 2) = (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) := pow_two q11EdgeS003G000082P01AtanDown
  have hBridge8 : (q11EdgeS003G000082P01AtanDown ^ 2) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P01AtanDown ^ 2)) = N3.frac (-13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13256933533219577361169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH6)) = q11EdgeS003G000082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P01AtanDown ^ 2) 5 0 q11EdgeS003G000082P01AtanH6 q11EdgeS003G000082P01AtanH5 q11EdgeS003G000082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1b902c705f045f93 : q11EdgeS003G000082P01AtanH4 = N3.frac (13178871613961944725517415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanH4_exact : hsum (-q11EdgeS003G000082P01AtanDown ^ 2) 4 2 = q11EdgeS003G000082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115138757737 : Int) * (115138757737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01AtanDown ^ 2) = (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) := pow_two q11EdgeS003G000082P01AtanDown
  have hBridge8 : (q11EdgeS003G000082P01AtanDown ^ 2) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P01AtanDown ^ 2)) = N3.frac (-13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P01AtanH4 = N3.frac (13178871613961944725517415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b902c705f045f93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13256933533219577361169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13256933533219577361169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH5) = N3.frac (-13256933533219577361169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13256933533219577361169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13178871613961944725517415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH5)) = N3.frac (13178871613961944725517415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13178871613961944725517415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13178871613961944725517415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH5)) = q11EdgeS003G000082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P01AtanDown ^ 2) 4 1 q11EdgeS003G000082P01AtanH5 q11EdgeS003G000082P01AtanH4 q11EdgeS003G000082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e485bdfdf8999a39 : q11EdgeS003G000082P01AtanH3 = N3.frac (143465682120555494877076316713929062716910341947679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanH3_exact : hsum (-q11EdgeS003G000082P01AtanDown ^ 2) 3 3 = q11EdgeS003G000082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115138757737 : Int) * (115138757737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01AtanDown ^ 2) = (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) := pow_two q11EdgeS003G000082P01AtanDown
  have hBridge8 : (q11EdgeS003G000082P01AtanDown ^ 2) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P01AtanDown ^ 2)) = N3.frac (-13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P01AtanH3 = N3.frac (143465682120555494877076316713929062716910341947679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e485bdfdf8999a39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P01AtanH4 = N3.frac (13178871613961944725517415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b902c705f045f93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13256933533219577361169 : Int) * (13178871613961944725517415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-174711425029127717869783103568993747003854258135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH4) = N3.frac (-174711425029127717869783103568993747003854258135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-174711425029127717869783103568993747003854258135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143465682120555494877076316713929062716910341947679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH4)) = N3.frac (143465682120555494877076316713929062716910341947679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143465682120555494877076316713929062716910341947679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143465682120555494877076316713929062716910341947679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH4)) = q11EdgeS003G000082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P01AtanDown ^ 2) 3 2 q11EdgeS003G000082P01AtanH4 q11EdgeS003G000082P01AtanH3 q11EdgeS003G000082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_292063eea7bf0b57 : q11EdgeS003G000082P01AtanH2 = N3.frac (1214915440830569277878616843536129802091601643377914343272385378482364121013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanH2_exact : hsum (-q11EdgeS003G000082P01AtanDown ^ 2) 2 4 = q11EdgeS003G000082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115138757737 : Int) * (115138757737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01AtanDown ^ 2) = (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) := pow_two q11EdgeS003G000082P01AtanDown
  have hBridge8 : (q11EdgeS003G000082P01AtanDown ^ 2) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P01AtanDown ^ 2)) = N3.frac (-13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P01AtanH2 = N3.frac (1214915440830569277878616843536129802091601643377914343272385378482364121013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_292063eea7bf0b57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P01AtanH3 = N3.frac (143465682120555494877076316713929062716910341947679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e485bdfdf8999a39
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13256933533219577361169 : Int) * (143465682120555494877076316713929062716910341947679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1901915012170212504521664895742545875368939431377918941177543802684276751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH3) = N3.frac (-1901915012170212504521664895742545875368939431377918941177543802684276751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1901915012170212504521664895742545875368939431377918941177543802684276751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214915440830569277878616843536129802091601643377914343272385378482364121013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH3)) = N3.frac (1214915440830569277878616843536129802091601643377914343272385378482364121013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214915440830569277878616843536129802091601643377914343272385378482364121013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214915440830569277878616843536129802091601643377914343272385378482364121013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH3)) = q11EdgeS003G000082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P01AtanDown ^ 2) 2 3 q11EdgeS003G000082P01AtanH3 q11EdgeS003G000082P01AtanH2 q11EdgeS003G000082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b2b44147557f5aa4 : q11EdgeS003G000082P01AtanH1 = N3.frac (2450958973241078126008320391129435330322939616421505037134234032122851367702071348819895571688601083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanH1_exact : hsum (-q11EdgeS003G000082P01AtanDown ^ 2) 1 5 = q11EdgeS003G000082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115138757737 : Int) * (115138757737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01AtanDown ^ 2) = (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) := pow_two q11EdgeS003G000082P01AtanDown
  have hBridge8 : (q11EdgeS003G000082P01AtanDown ^ 2) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P01AtanDown ^ 2)) = N3.frac (-13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P01AtanH1 = N3.frac (2450958973241078126008320391129435330322939616421505037134234032122851367702071348819895571688601083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2b44147557f5aa4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P01AtanH2 = N3.frac (1214915440830569277878616843536129802091601643377914343272385378482364121013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_292063eea7bf0b57
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13256933533219577361169 : Int) * (1214915440830569277878616843536129802091601643377914343272385378482364121013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-16106053247573019157929679496397362043184106900428912154599024911812415574568486456625638723144197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH2) = N3.frac (-16106053247573019157929679496397362043184106900428912154599024911812415574568486456625638723144197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-16106053247573019157929679496397362043184106900428912154599024911812415574568486456625638723144197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2450958973241078126008320391129435330322939616421505037134234032122851367702071348819895571688601083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH2)) = N3.frac (2450958973241078126008320391129435330322939616421505037134234032122851367702071348819895571688601083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2450958973241078126008320391129435330322939616421505037134234032122851367702071348819895571688601083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2450958973241078126008320391129435330322939616421505037134234032122851367702071348819895571688601083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH2)) = q11EdgeS003G000082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P01AtanDown ^ 2) 1 4 q11EdgeS003G000082P01AtanH2 q11EdgeS003G000082P01AtanH1 q11EdgeS003G000082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_618eead058266295 : q11EdgeS003G000082P01AtanH0 = N3.frac (8915003627370233189752329671342083182919695366867833715439560669915747406353484626091448112191651531602444142955367809001813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanH0_exact : hsum (-q11EdgeS003G000082P01AtanDown ^ 2) 0 6 = q11EdgeS003G000082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115138757737 : Int) * (115138757737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P01AtanDown ^ 2) = (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) := pow_two q11EdgeS003G000082P01AtanDown
  have hBridge8 : (q11EdgeS003G000082P01AtanDown ^ 2) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P01AtanDown ^ 2)) = N3.frac (-13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P01AtanH0 = N3.frac (8915003627370233189752329671342083182919695366867833715439560669915747406353484626091448112191651531602444142955367809001813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_618eead058266295
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P01AtanH1 = N3.frac (2450958973241078126008320391129435330322939616421505037134234032122851367702071348819895571688601083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2b44147557f5aa4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13256933533219577361169 : Int) * (2450958973241078126008320391129435330322939616421505037134234032122851367702071348819895571688601083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-32492200200905073405430259648352961632735205285425756518674000497596603934870113300273036924026054322960347930202255546027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH1) = N3.frac (-32492200200905073405430259648352961632735205285425756518674000497596603934870113300273036924026054322960347930202255546027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-32492200200905073405430259648352961632735205285425756518674000497596603934870113300273036924026054322960347930202255546027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915003627370233189752329671342083182919695366867833715439560669915747406353484626091448112191651531602444142955367809001813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH1)) = N3.frac (8915003627370233189752329671342083182919695366867833715439560669915747406353484626091448112191651531602444142955367809001813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915003627370233189752329671342083182919695366867833715439560669915747406353484626091448112191651531602444142955367809001813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915003627370233189752329671342083182919695366867833715439560669915747406353484626091448112191651531602444142955367809001813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P01AtanDown ^ 2)) * q11EdgeS003G000082P01AtanH1)) = q11EdgeS003G000082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P01AtanDown ^ 2) 0 5 q11EdgeS003G000082P01AtanH1 q11EdgeS003G000082P01AtanH0 q11EdgeS003G000082P01AtanH1_exact hBridge33
theorem q11EdgeS003G000082P01AtanP0_exact : (q11EdgeS003G000082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G000082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_42f950e9775cf36d : q11EdgeS003G000082P01AtanP1 = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanP1_exact : (q11EdgeS003G000082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G000082P01AtanP1 = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42f950e9775cf36d
  have hBridge2 : q11EdgeS003G000082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115138757737 : Int) * (115138757737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P01AtanDown ^ 2) = (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) := pow_two q11EdgeS003G000082P01AtanDown
  have hBridge10 : (q11EdgeS003G000082P01AtanDown ^ 2) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13256933533219577361169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P01AtanP0 * (q11EdgeS003G000082P01AtanDown ^ 2)) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13256933533219577361169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13256933533219577361169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P01AtanP0 * (q11EdgeS003G000082P01AtanDown ^ 2)) = q11EdgeS003G000082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P01AtanDown ^ 2) 0 q11EdgeS003G000082P01AtanP0 q11EdgeS003G000082P01AtanP1 q11EdgeS003G000082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49d46a8e0a5b85e4 : q11EdgeS003G000082P01AtanP2 = N3.frac (175746286704201707053786150577691941469046561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanP2_exact : (q11EdgeS003G000082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G000082P01AtanP2 = N3.frac (175746286704201707053786150577691941469046561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49d46a8e0a5b85e4
  have hBridge2 : q11EdgeS003G000082P01AtanP1 = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42f950e9775cf36d
  have hBridge3 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115138757737 : Int) * (115138757737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P01AtanDown ^ 2) = (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) := pow_two q11EdgeS003G000082P01AtanDown
  have hBridge10 : (q11EdgeS003G000082P01AtanDown ^ 2) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13256933533219577361169 : Int) * (13256933533219577361169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (175746286704201707053786150577691941469046561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P01AtanP1 * (q11EdgeS003G000082P01AtanDown ^ 2)) = N3.frac (175746286704201707053786150577691941469046561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175746286704201707053786150577691941469046561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (175746286704201707053786150577691941469046561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P01AtanP1 * (q11EdgeS003G000082P01AtanDown ^ 2)) = q11EdgeS003G000082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P01AtanDown ^ 2) 1 q11EdgeS003G000082P01AtanP1 q11EdgeS003G000082P01AtanP2 q11EdgeS003G000082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1806e0b291d654dd : q11EdgeS003G000082P01AtanP3 = N3.frac (2329856841547753568106939375103967157099164717485599658158774389809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanP3_exact : (q11EdgeS003G000082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G000082P01AtanP3 = N3.frac (2329856841547753568106939375103967157099164717485599658158774389809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1806e0b291d654dd
  have hBridge2 : q11EdgeS003G000082P01AtanP2 = N3.frac (175746286704201707053786150577691941469046561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49d46a8e0a5b85e4
  have hBridge3 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115138757737 : Int) * (115138757737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P01AtanDown ^ 2) = (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) := pow_two q11EdgeS003G000082P01AtanDown
  have hBridge10 : (q11EdgeS003G000082P01AtanDown ^ 2) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175746286704201707053786150577691941469046561 : Int) * (13256933533219577361169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2329856841547753568106939375103967157099164717485599658158774389809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P01AtanP2 * (q11EdgeS003G000082P01AtanDown ^ 2)) = N3.frac (2329856841547753568106939375103967157099164717485599658158774389809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2329856841547753568106939375103967157099164717485599658158774389809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2329856841547753568106939375103967157099164717485599658158774389809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P01AtanP2 * (q11EdgeS003G000082P01AtanDown ^ 2)) = q11EdgeS003G000082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P01AtanDown ^ 2) 2 q11EdgeS003G000082P01AtanP2 q11EdgeS003G000082P01AtanP3 q11EdgeS003G000082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_094b129d5b6994df : q11EdgeS003G000082P01AtanP4 = N3.frac (30886757290315465715025880621998673433060986712904395006377950612136617706934478385926721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanP4_exact : (q11EdgeS003G000082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G000082P01AtanP4 = N3.frac (30886757290315465715025880621998673433060986712904395006377950612136617706934478385926721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_094b129d5b6994df
  have hBridge2 : q11EdgeS003G000082P01AtanP3 = N3.frac (2329856841547753568106939375103967157099164717485599658158774389809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1806e0b291d654dd
  have hBridge3 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115138757737 : Int) * (115138757737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P01AtanDown ^ 2) = (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) := pow_two q11EdgeS003G000082P01AtanDown
  have hBridge10 : (q11EdgeS003G000082P01AtanDown ^ 2) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2329856841547753568106939375103967157099164717485599658158774389809 : Int) * (13256933533219577361169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (30886757290315465715025880621998673433060986712904395006377950612136617706934478385926721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P01AtanP3 * (q11EdgeS003G000082P01AtanDown ^ 2)) = N3.frac (30886757290315465715025880621998673433060986712904395006377950612136617706934478385926721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30886757290315465715025880621998673433060986712904395006377950612136617706934478385926721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (30886757290315465715025880621998673433060986712904395006377950612136617706934478385926721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P01AtanP3 * (q11EdgeS003G000082P01AtanDown ^ 2)) = q11EdgeS003G000082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P01AtanDown ^ 2) 3 q11EdgeS003G000082P01AtanP3 q11EdgeS003G000082P01AtanP4 q11EdgeS003G000082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a62ba45623c3aa0c : q11EdgeS003G000082P01AtanP5 = N3.frac (409463688454397346246913261581883785935781306671419835407792520797134695376340419889261295462000548783784896849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanP5_exact : (q11EdgeS003G000082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G000082P01AtanP5 = N3.frac (409463688454397346246913261581883785935781306671419835407792520797134695376340419889261295462000548783784896849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a62ba45623c3aa0c
  have hBridge2 : q11EdgeS003G000082P01AtanP4 = N3.frac (30886757290315465715025880621998673433060986712904395006377950612136617706934478385926721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_094b129d5b6994df
  have hBridge3 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115138757737 : Int) * (115138757737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P01AtanDown ^ 2) = (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) := pow_two q11EdgeS003G000082P01AtanDown
  have hBridge10 : (q11EdgeS003G000082P01AtanDown ^ 2) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30886757290315465715025880621998673433060986712904395006377950612136617706934478385926721 : Int) * (13256933533219577361169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (409463688454397346246913261581883785935781306671419835407792520797134695376340419889261295462000548783784896849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P01AtanP4 * (q11EdgeS003G000082P01AtanDown ^ 2)) = N3.frac (409463688454397346246913261581883785935781306671419835407792520797134695376340419889261295462000548783784896849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (409463688454397346246913261581883785935781306671419835407792520797134695376340419889261295462000548783784896849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (409463688454397346246913261581883785935781306671419835407792520797134695376340419889261295462000548783784896849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P01AtanP4 * (q11EdgeS003G000082P01AtanDown ^ 2)) = q11EdgeS003G000082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P01AtanDown ^ 2) 4 q11EdgeS003G000082P01AtanP4 q11EdgeS003G000082P01AtanP5 q11EdgeS003G000082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c0526305416bc9cc : q11EdgeS003G000082P01AtanP6 = N3.frac (5428232902106874076972258216690369406970834057298708363354094500871502226188436756040239709164733240894432880912027477503220283056481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanP6_exact : (q11EdgeS003G000082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G000082P01AtanP6 = N3.frac (5428232902106874076972258216690369406970834057298708363354094500871502226188436756040239709164733240894432880912027477503220283056481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0526305416bc9cc
  have hBridge2 : q11EdgeS003G000082P01AtanP5 = N3.frac (409463688454397346246913261581883785935781306671419835407792520797134695376340419889261295462000548783784896849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a62ba45623c3aa0c
  have hBridge3 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115138757737 : Int) * (115138757737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13256933533219577361169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P01AtanDown ^ 2) = (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanDown) := pow_two q11EdgeS003G000082P01AtanDown
  have hBridge10 : (q11EdgeS003G000082P01AtanDown ^ 2) = N3.frac (13256933533219577361169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (409463688454397346246913261581883785935781306671419835407792520797134695376340419889261295462000548783784896849 : Int) * (13256933533219577361169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5428232902106874076972258216690369406970834057298708363354094500871502226188436756040239709164733240894432880912027477503220283056481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P01AtanP5 * (q11EdgeS003G000082P01AtanDown ^ 2)) = N3.frac (5428232902106874076972258216690369406970834057298708363354094500871502226188436756040239709164733240894432880912027477503220283056481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5428232902106874076972258216690369406970834057298708363354094500871502226188436756040239709164733240894432880912027477503220283056481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5428232902106874076972258216690369406970834057298708363354094500871502226188436756040239709164733240894432880912027477503220283056481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P01AtanP5 * (q11EdgeS003G000082P01AtanDown ^ 2)) = q11EdgeS003G000082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P01AtanDown ^ 2) 5 q11EdgeS003G000082P01AtanP5 q11EdgeS003G000082P01AtanP6 q11EdgeS003G000082P01AtanP5_exact hBridge19
def q11EdgeS003G000082P01AtanSeries : QI := ⟨((16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023 : Rat) / (45045 * 2 ^ 520)), ((16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G000082P01AtanShifted : QI := ⟨((16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023 : Rat) / (45045 * 2 ^ 520)), ((16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G000082P01AtanPositive : QI := ⟨((4324582633432914208613713481231334024667808409255980012275839043591583750332243550268353540796485160174224519954818691448768738157980488837334918360969153635002812040911624307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4324582633435678918356715836206764938456534300907593523132113201142528174363506043816477352606270611328323687540200545500694572564548191789528935025021065255399874204473124749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G000082P01AtanValue : QI := ⟨((50387130835 : Rat) / 34359738368), ((1612388186723 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a1e3bdca0d113f9a : q11EdgeS003G000082P01AtanSeries.lo = N3.frac (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec5e18dba93cd7d8 : q11EdgeS003G000082P01AtanSeries.hi = N3.frac (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanSeries_exact : atser q11EdgeS003G000082P01AtanRatio = q11EdgeS003G000082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082P01AtanRatio q11EdgeS003G000082P01AtanDown q11EdgeS003G000082P01AtanUp q11EdgeS003G000082P01AtanH0 q11EdgeS003G000082P01AtanP6 q11EdgeS003G000082P01AtanSeries
    q11EdgeS003G000082P01AtanDown_exact q11EdgeS003G000082P01AtanUp_exact q11EdgeS003G000082P01AtanH0_exact q11EdgeS003G000082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P01AtanDown = N3.frac (115138757737) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082P01AtanUp = N3.frac (57569378869) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G000082P01AtanH0 = N3.frac (8915003627370233189752329671342083182919695366867833715439560669915747406353484626091448112191651531602444142955367809001813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_618eead058266295
  have hBridge7 : q11EdgeS003G000082P01AtanP6 = N3.frac (5428232902106874076972258216690369406970834057298708363354094500871502226188436756040239709164733240894432880912027477503220283056481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0526305416bc9cc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (115138757737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115138757737 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G000082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (115138757737 : Int) * (8915003627370233189752329671342083182919695366867833715439560669915747406353484626091448112191651531602444142955367809001813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1026462442876257501640090237060012947251092661171636842659996172439142664821419960949297273397140561811098815572812689364388234800777181 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanH0) = N3.frac (1026462442876257501640090237060012947251092661171636842659996172439142664821419960949297273397140561811098815572812689364388234800777181) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (115138757737 : Int) * (5428232902106874076972258216690369406970834057298708363354094500871502226188436756040239709164733240894432880912027477503220283056481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (624999993055695811230874329281320093090251221548144758891242855482847830188366596564463331296925559247574968667336903341730497808184731746743497 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanP6) = N3.frac (624999993055695811230874329281320093090251221548144758891242855482847830188366596564463331296925559247574968667336903341730497808184731746743497) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (624999993055695811230874329281320093090251221548144758891242855482847830188366596564463331296925559247574968667336903341730497808184731746743497 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (624999993055695811230874329281320093090251221548144758891242855482847830188366596564463331296925559247574968667336903341730497808184731746743497 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanP6) / (13 : Rat)) = N3.frac (624999993055695811230874329281320093090251221548144758891242855482847830188366596564463331296925559247574968667336903341730497808184731746743497) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1026462442876257501640090237060012947251092661171636842659996172439142664821419960949297273397140561811098815572812689364388234800777181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (624999993055695811230874329281320093090251221548144758891242855482847830188366596564463331296925559247574968667336903341730497808184731746743497 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanH0) - ((q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanP6) / (13 : Rat))) = N3.frac (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1026462442876257501640090237060012947251092661171636842659996172439142664821419960949297273397140561811098815572812689364388234800777181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (624999993055695811230874329281320093090251221548144758891242855482847830188366596564463331296925559247574968667336903341730497808184731746743497 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16131920350753748664417710284481931164012742719572467752693538735585785195998321682572625440084490440570058887327155448901434917833587509516653939487280033625233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanH0) + ((q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanP6) / (13 : Rat))) = N3.frac (16131920350753748664417710284481931164012742719572467752693538735585785195998321682572625440084490440570058887327155448901434917833587509516653939487280033625233) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57569378869 : Int) * 1099511627776 - (115138757737 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G000082P01AtanUp - q11EdgeS003G000082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16131920350753748664417710284481931164012742719572467752693538735585785195998321682572625440084490440570058887327155448901434917833587509516653939487280033625233 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanH0) + ((q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P01AtanUp - q11EdgeS003G000082P01AtanDown)) = N3.frac (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G000082P01AtanSeries.lo = N3.frac (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1e3bdca0d113f9a
  have hBridge52 : q11EdgeS003G000082P01AtanSeries.hi = N3.frac (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec5e18dba93cd7d8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanH0) - ((q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanP6) / (13 : Rat))) = q11EdgeS003G000082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanH0) + ((q11EdgeS003G000082P01AtanDown * q11EdgeS003G000082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P01AtanUp - q11EdgeS003G000082P01AtanDown)) = q11EdgeS003G000082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_772c0b680cf80b82 : q11EdgeS003G000082P01AtanShifted.lo = N3.frac (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20909c2ae31238d2 : q11EdgeS003G000082P01AtanShifted.hi = N3.frac (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanShifted_exact : atanS q11EdgeS003G000082P01AtanReduced = q11EdgeS003G000082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082P01AtanReduced q11EdgeS003G000082P01AtanRatio q11EdgeS003G000082P01AtanIndex q11EdgeS003G000082P01AtanSeries q11EdgeS003G000082P01AtanShifted
    q11EdgeS003G000082P01AtanIndex_exact q11EdgeS003G000082P01AtanRatio_exact q11EdgeS003G000082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P01AtanSeries.lo = N3.frac (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1e3bdca0d113f9a
  have hBridge5 : q11EdgeS003G000082P01AtanSeries.hi = N3.frac (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec5e18dba93cd7d8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G000082P01AtanSeries.lo) = N3.frac (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G000082P01AtanSeries.hi) = N3.frac (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G000082P01AtanShifted.lo = N3.frac (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_772c0b680cf80b82
  have hBridge17 : q11EdgeS003G000082P01AtanShifted.hi = N3.frac (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20909c2ae31238d2
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G000082P01AtanSeries.lo) = q11EdgeS003G000082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G000082P01AtanSeries.hi) = q11EdgeS003G000082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G000082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9cc7467bf81dc948 : q11EdgeS003G000082P01AtanPositive.lo = N3.frac (4324582633432914208613713481231334024667808409255980012275839043591583750332243550268353540796485160174224519954818691448768738157980488837334918360969153635002812040911624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bab4272cfd544663 : q11EdgeS003G000082P01AtanPositive.hi = N3.frac (4324582633435678918356715836206764938456534300907593523132113201142528174363506043816477352606270611328323687540200545500694572564548191789528935025021065255399874204473124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P01AtanPositive_exact : atanP q11EdgeS003G000082P01AtanMagnitude = q11EdgeS003G000082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082P01AtanMagnitude q11EdgeS003G000082P01AtanReduced q11EdgeS003G000082P01AtanShifted q11EdgeS003G000082P01AtanPositive
    q11EdgeS003G000082P01AtanReduced_exact q11EdgeS003G000082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P01AtanMagnitude = N3.frac (5067220320881262005087) (530629634275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (530629634275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530629634274999999999 rfl
  have hInt7 : (1 : Int) * 530629634275000000000 < (5067220320881262005087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4536590686606262005086 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082P01AtanShifted.lo = N3.frac (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_772c0b680cf80b82
  have hBridge24 : q11EdgeS003G000082P01AtanShifted.hi = N3.frac (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20909c2ae31238d2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16131920350894367827866694154544515211228775895814913356029882361076235921244646552547761782442809628982553883168049853013798679161912963581127480298901874603153 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4324582633432914208613713481231334024667808409255980012275839043591583750332243550268353540796485160174224519954818691448768738157980488837334918360969153635002812040911624307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P01AtanShifted.hi) = N3.frac (4324582633432914208613713481231334024667808409255980012275839043591583750332243550268353540796485160174224519954818691448768738157980488837334918360969153635002812040911624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16131920350749417414465834312510101204910823171327352311728210092406668883009825547109420059570298709684171193201569754368570273093429317166843219296275101191023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4324582633435678918356715836206764938456534300907593523132113201142528174363506043816477352606270611328323687540200545500694572564548191789528935025021065255399874204473124749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P01AtanShifted.lo) = N3.frac (4324582633435678918356715836206764938456534300907593523132113201142528174363506043816477352606270611328323687540200545500694572564548191789528935025021065255399874204473124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082P01AtanPositive.lo = N3.frac (4324582633432914208613713481231334024667808409255980012275839043591583750332243550268353540796485160174224519954818691448768738157980488837334918360969153635002812040911624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cc7467bf81dc948
  have hBridge46 : q11EdgeS003G000082P01AtanPositive.hi = N3.frac (4324582633435678918356715836206764938456534300907593523132113201142528174363506043816477352606270611328323687540200545500694572564548191789528935025021065255399874204473124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bab4272cfd544663
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4324582633432914208613713481231334024667808409255980012275839043591583750332243550268353540796485160174224519954818691448768738157980488837334918360969153635002812040911624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4324582633432914208613713481231334024667808409255980012275839043591583750332243550268353540796485160174224519954818691448768738157980488837334918360969153635002812040911624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P01AtanShifted.hi) = q11EdgeS003G000082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4324582633435678918356715836206764938456534300907593523132113201142528174363506043816477352606270611328323687540200545500694572564548191789528935025021065255399874204473124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4324582633435678918356715836206764938456534300907593523132113201142528174363506043816477352606270611328323687540200545500694572564548191789528935025021065255399874204473124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P01AtanShifted.lo) = q11EdgeS003G000082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082P01AtanValue_exact : atanI q11EdgeS003G000082P01AtanArgument = q11EdgeS003G000082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082P01AtanArgument q11EdgeS003G000082P01AtanMagnitude q11EdgeS003G000082P01AtanPositive q11EdgeS003G000082P01AtanValue
    q11EdgeS003G000082P01AtanMagnitude_exact q11EdgeS003G000082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P01AtanArgument = N3.frac (5067220320881262005087) (530629634275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (530629634275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530629634274999999999 rfl
  have hInt7 : (0 : Int) * 530629634275000000000 ≤ (5067220320881262005087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5067220320881262005087 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P01AtanPositive.lo = N3.frac (4324582633432914208613713481231334024667808409255980012275839043591583750332243550268353540796485160174224519954818691448768738157980488837334918360969153635002812040911624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cc7467bf81dc948
  have hBridge10 : q11EdgeS003G000082P01AtanPositive.hi = N3.frac (4324582633435678918356715836206764938456534300907593523132113201142528174363506043816477352606270611328323687540200545500694572564548191789528935025021065255399874204473124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bab4272cfd544663
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1612388186720 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4324582633432914208613713481231334024667808409255980012275839043591583750332243550268353540796485160174224519954818691448768738157980488837334918360969153635002812040911624307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2876642087742766978648362914090457560020560919478025442531605189372613406879633287275755460754672547593337155337195955945073802970560012525695504250263189440112748749737951232 rfl
  have hInt13 : (4324582633432914208613713481231334024667808409255980012275839043591583750332243550268353540796485160174224519954818691448768738157980488837334918360969153635002812040911624307 : Int) * 1099511627776 < ((1612388186720 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 72355510910867232046519683781526516211411899802171626313892004145193530301338019218582565421734507583896658393322912027130023451628138076048166255005648959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G000082P01AtanPositive.lo) = N3.frac (1612388186720) 1099511627776 := root129_rdn_cert (1612388186720 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1612388186723 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4324582633435678918356715836206764938456534300907593523132113201142528174363506043816477352606270611328323687540200545500694572564548191789528935025021065255399874204473124749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18477400292184501696014225219617894499195699333877856202596115061195725952000788050173292167972003968687339041993635992948208242267684181594852746989135545878453218101428223 rfl
  have hInt17 : (4324582633435678918356715836206764938456534300907593523132113201142528174363506043816477352606270611328323687540200545500694572564548191789528935025021065255399874204473124749 : Int) * 1099511627776 ≤ (1612388186723 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2930520198361449708998868372652366181732777119946319212642901078456611211228970518444164734008435051208546474688525231979255618179920466420148817758279702854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G000082P01AtanPositive.hi) = N3.frac (1612388186723) 1099511627776 := root129_rup_cert (1612388186723 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082P01AtanValue.lo = N3.frac (50387130835) (34359738368) := rfl
  have hBridge20 : q11EdgeS003G000082P01AtanValue.hi = N3.frac (1612388186723) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1612388186720 : Int) * 34359738368 = (50387130835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082P01AtanPositive.lo) = q11EdgeS003G000082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1612388186723 : Int) * 1099511627776 = (1612388186723 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082P01AtanPositive.hi) = q11EdgeS003G000082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082P01 : EV := ⟨⟨((-316049888709 : Rat) / 1099511627776), ((-158024944353 : Rat) / 549755813888)⟩, ⟨((1546794479389 : Rat) / 2199023255552), ((1546794479391 : Rat) / 2199023255552)⟩, ⟨((50387130835 : Rat) / 34359738368), ((1612388186723 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G000082P01AtU_exact : edge q11EdgeS003G000082P01U q11EdgeS003G000082Y = q11EdgeS003G000082P01 := by
  refine q11Edge082_exact q11EdgeS003G000082P01U q11EdgeS003G000082Y q11EdgeS003G000082P01LogArgument q11EdgeS003G000082P01AtanArgument q11EdgeS003G000082P01LogValue q11EdgeS003G000082P01AtanValue q11EdgeS003G000082P01
    q11EdgeS003G000082P01LogArgument_exact q11EdgeS003G000082P01AtanArgument_exact q11EdgeS003G000082P01LogValue_exact q11EdgeS003G000082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P01U = N3.frac (5067220320881262005087) (2521476921398968002500) := rfl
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
  have hInt17 : 0 < (2521476921398968002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2521476921398968002499 rfl
  have hInt18 : (0 : Int) * 2521476921398968002500 ≤ (5067220320881262005087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5067220320881262005087 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082P01LogValue.lo = N3.frac (1546794479389) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G000082P01LogValue.hi = N3.frac (1546794479391) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1546794479389 : Int) * (2199023255552 : Int) = (1546794479389 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.lo) = N3.frac (1546794479389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1546794479391 : Int) * (2199023255552 : Int) = (1546794479391 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.hi) = N3.frac (1546794479391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082P01AtanValue.lo = N3.frac (50387130835) (34359738368) := rfl
  have hBridge37 : q11EdgeS003G000082P01AtanValue.hi = N3.frac (1612388186723) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1546794479389 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-652228776163 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.lo) - (1 : Rat)) = N3.frac (-652228776163) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5067220320881262005087 : Int) * (-652228776163 : Int) * (5544786388493993031110628474880000 : Int) = (-3304986908436669671216845490341181 : Int) * 2521476921398968002500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3304986908436669671216845490341181) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270741522875683253472198656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (50387130835 : Int) * (270741522875683253472198656 : Int) = (83552827522320704280078125 : Int) * 1008590768559587201 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082P01AtanValue.lo) = N3.frac (83552827522320704280078125) (270741522875683253472198656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270741522875683253472198656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3304986908436669671216845490341181 : Int) * 270741522875683253472198656 + (83552827522320704280078125 : Int) * 5544786388493993031110628474880000) * (5544786388493993031110628474880000 : Int) = (-1593825000779541647560845490341181 : Int) * 5544786388493993031110628474880000 * 270741522875683253472198656 := rfl
  have hBridge57 : ((q11EdgeS003G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P01AtanValue.lo)) = N3.frac (-1593825000779541647560845490341181) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1546794479391 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-652228776161 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.hi) - (1 : Rat)) = N3.frac (-652228776161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5067220320881262005087 : Int) * (-652228776161 : Int) * (5544786388493993031110628474880000 : Int) = (-3304986908426535230575082966331007 : Int) * 2521476921398968002500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3304986908426535230575082966331007) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (1612388186723 : Int) * (8663728732021864111110356992 : Int) = (2673690480719237189783828125 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082P01AtanValue.hi) = N3.frac (2673690480719237189783828125) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3304986908426535230575082966331007 : Int) * 8663728732021864111110356992 + (2673690480719237189783828125 : Int) * 5544786388493993031110628474880000) * (5544786388493993031110628474880000 : Int) = (-1593825000766223429113432966331007 : Int) * 5544786388493993031110628474880000 * 8663728732021864111110356992 := rfl
  have hBridge77 : ((q11EdgeS003G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P01AtanValue.hi)) = N3.frac (-1593825000766223429113432966331007) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5544786388493993031110628474880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-316049888709 : Int) * 5544786388493993031110628474880000 ≤ (-1593825000779541647560845490341181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1506229768725579065009595213676544 rfl
  have hInt80 : (-1593825000779541647560845490341181 : Int) * 1099511627776 < ((-316049888709 : Int)+1) * 5544786388493993031110628474880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4038556619768413966101033261203455 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P01AtanValue.lo))) = N3.frac (-316049888709) 1099511627776 := root129_rdn_cert (-316049888709 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5544786388493993031110628474880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-316049888706 : Int)-1) * 5544786388493993031110628474880000 < (-1593825000766223429113432966331007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5060193035928488732583436188909567 rfl
  have hInt84 : (-1593825000766223429113432966331007 : Int) * 1099511627776 ≤ (-316049888706 : Int) * 5544786388493993031110628474880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 484593352565504298527192285970432 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P01AtanValue.hi))) = N3.frac (-316049888706) 1099511627776 := root129_rup_cert (-316049888706 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082P01.g.lo = N3.frac (-316049888709) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-316049888709 : Int) * 1099511627776 = (-316049888709 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P01AtanValue.lo))) = q11EdgeS003G000082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082P01.g.hi = N3.frac (-158024944353) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-316049888706 : Int) * 549755813888 = (-158024944353 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P01AtanValue.hi))) = q11EdgeS003G000082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082P01.l.lo = N3.frac (1546794479389) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1546794479389 : Int) * 2199023255552 = (1546794479389 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.lo) = q11EdgeS003G000082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082P01.l.hi = N3.frac (1546794479391) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1546794479391 : Int) * 2199023255552 = (1546794479391 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P01LogValue.hi) = q11EdgeS003G000082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082P01.a.lo = N3.frac (50387130835) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (50387130835 : Int) * 34359738368 = (50387130835 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS003G000082P01AtanValue.lo = q11EdgeS003G000082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082P01.a.hi = N3.frac (1612388186723) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1612388186723 : Int) * 1099511627776 = (1612388186723 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G000082P01AtanValue.hi = q11EdgeS003G000082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082P01_exact : edge (q11EdgeS003G000082X - pinnedEdge 1) q11EdgeS003G000082Y = q11EdgeS003G000082P01 := by
  rw [q11EdgeS003G000082P01U_exact]
  exact q11EdgeS003G000082P01AtU_exact

end Li2Lean.P0.Q11Data
end
